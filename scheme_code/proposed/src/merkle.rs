//! Poseidon binary Merkle trees of already domain-separated leaves.
use std::{collections::HashMap, sync::OnceLock};
use ark_crypto_primitives::sponge::poseidon::find_poseidon_ark_and_mds;
use ark_ff::{Field, Zero};
use ark_r1cs_std::fields::{fp::FpVar, FieldVar};
use ark_relations::r1cs::SynthesisError;
use crate::{Fr, Result, util::need};

pub const MAX_DEPTH: usize = 12; // 4096 experimental members; not a protocol limit.
const RF: usize = 8;
const RP: usize = 57;
const NODE: u64 = 2;
const EMPTY: u64 = 5;
type Constants = (Vec<Vec<Fr>>, Vec<Vec<Fr>>);
fn constants() -> &'static Constants {
    static C: OnceLock<Constants> = OnceLock::new();
    // Poseidon t=3, alpha=5, 8 full, 57 partial rounds, capacity=1.
    // Deterministic Grain LFSR, as in arkworks and the Poseidon reference.
    C.get_or_init(|| find_poseidon_ark_and_mds::<Fr>(255, 2, RF as u64, RP as u64, 0))
}
fn full(round: usize) -> bool { round < RF/2 || round >= RF/2 + RP }
/// Fixed arity hash, capacity/domain tag in state[0], output state[0].
pub fn poseidon(tag: u64, a: Fr, b: Fr) -> Fr {
    let (rc, mds) = constants();
    let mut x = [Fr::from(tag), a, b];
    for r in 0..RF+RP {
        for j in 0..3 { x[j] += rc[r][j]; if full(r) || j == 0 { x[j] = x[j].pow([5]); } }
        x = std::array::from_fn(|i| (0..3).map(|j| mds[i][j]*x[j]).sum());
    }
    x[0]
}
pub(crate) fn poseidon_var(tag: u64, a: FpVar<Fr>, b: FpVar<Fr>) -> std::result::Result<FpVar<Fr>, SynthesisError> {
    let (rc, mds) = constants();
    let mut x = [FpVar::Constant(Fr::from(tag)), a, b];
    for r in 0..RF+RP {
        for j in 0..3 {
            x[j] = &x[j] + rc[r][j];
            if full(r) || j == 0 { let x2=x[j].square()?; let x4=x2.square()?; x[j]=&x4*&x[j]; }
        }
        x = std::array::from_fn(|i| (0..3).fold(FpVar::Constant(Fr::zero()), |acc,j| acc + &x[j]*mds[i][j]));
    }
    Ok(x[0].clone())
}
/// Roots are supplied by the verifier's current trusted registry, never the request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Root { pub depth: usize, pub value: Fr }
#[derive(Clone, Debug)]
pub struct Path { pub siblings: Vec<Fr>, pub right: Vec<bool> }
impl Path { pub fn blank(depth:usize)->Self {Self{siblings:vec![Fr::zero();depth],right:vec![false;depth]}} }
#[derive(Clone)]
pub struct Tree { depth:usize, empty:Fr, levels:Vec<Vec<Fr>>, positions:HashMap<Fr,usize>, free:Vec<usize> }
pub fn depth_for(n:usize)->Result<usize>{need((1..=(1usize<<MAX_DEPTH)).contains(&n),"Merkle capacity")?;Ok((usize::BITS-(n-1).leading_zeros()).max(1) as usize)}
impl Tree {
    pub fn new(depth:usize,domain:u64)->Result<Self>{need((1..=MAX_DEPTH).contains(&depth),"Merkle depth")?;let empty=poseidon(EMPTY,Fr::from(domain),Fr::zero());let mut pad=empty;let mut levels=Vec::new();for h in 0..=depth{levels.push(vec![pad;1usize<<(depth-h)]);pad=poseidon(NODE,pad,pad);}Ok(Self{depth,empty,levels,positions:HashMap::new(),free:(0..1usize<<depth).rev().collect()})}
    pub fn root(&self)->Root{Root{depth:self.depth,value:self.levels[self.depth][0]}}
    pub fn len(&self)->usize{self.positions.len()}
    pub fn is_empty(&self)->bool{self.positions.is_empty()}
    pub fn contains(&self,leaf:Fr)->bool{self.positions.contains_key(&leaf)}
    pub fn capacity(&self)->usize{1usize<<self.depth}
    pub fn insert(&mut self,leaf:Fr)->Result<()> {need(leaf!=self.empty&&!self.contains(leaf),"Merkle duplicate/reserved leaf")?;let i=self.free.pop().ok_or("Merkle tree full")?;self.positions.insert(leaf,i);self.write(i,leaf);Ok(())}
    pub fn remove(&mut self,leaf:Fr)->Result<()> {let i=self.positions.remove(&leaf).ok_or("Merkle leaf absent")?;self.write(i,self.empty);self.free.push(i);Ok(())}
    fn write(&mut self,mut i:usize,v:Fr){self.levels[0][i]=v;for h in 0..self.depth{let j=i&!1;let v=poseidon(NODE,self.levels[h][j],self.levels[h][j+1]);i/=2;self.levels[h+1][i]=v;}}
    pub fn path(&self,leaf:Fr)->Result<Path>{let mut i=*self.positions.get(&leaf).ok_or("Merkle nonmember")?;let mut p=Path{siblings:Vec::new(),right:Vec::new()};for h in 0..self.depth{p.siblings.push(self.levels[h][i^1]);p.right.push(i&1==1);i/=2;}Ok(p)}
}
pub fn evaluate(leaf:Fr,path:&Path)->Result<Fr>{need(path.siblings.len()==path.right.len(),"Merkle path shape")?;let mut v=leaf;for (&s,&r) in path.siblings.iter().zip(&path.right){v=if r{poseidon(NODE,s,v)}else{poseidon(NODE,v,s)};}Ok(v)}
