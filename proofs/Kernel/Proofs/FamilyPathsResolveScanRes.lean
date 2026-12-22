import Kernel.Proofs.FamilyPathsResolveScanExit

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Proofs.Direct.FsRun Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Spec.Guarantees.Transport
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def scanRes (m0 : Ram) (cur : BitVec 32) (a : Addr) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, i => if Matched m0 cur a i then some i
    else if i+1 = 256 then none else scanRes m0 cur a fuel (i+1)

def ScanAt (m0 : Ram) (s : Addr) (f : BitVec 8) (cur : BitVec 32) (a p12 p13 : Addr) :
    Option Nat → View → Prop
  | none, z => LEnd m0 s f cur a p12 p13 z
  | some j, z => 1 ≤ j ∧ j < 256 ∧ LFound m0 s f cur a p12 p13 j z

variable {m0 : Ram} {s : Addr} {f : BitVec 8} {cur : BitVec 32} {a p12 p13 : Addr}

theorem dir_scan_res (st : Stack s) (cs : CallStack (s+80))
    (hrd : ∀ i, i < 256 → Readable64 (nameField i) a)
    (hlow : ∀ i, i < 256 → ∀ k, k < 64 → 0x100000 ≤ (nameField i + bump k).toNat ∧
      (nameField i + bump k).toNat < 0x62a000 ∧
      0x100000 ≤ (a + bump k).toNat ∧ (a + bump k).toNat < 0x62a000)
    (fl : memLoad m0 (s+135) 8 = f) (cw : memLoad m0 (s+128) 32 = cur)
    (nm : memLoad m0 (s+88) 64 = a) :
    ∀ fuel i, 256 ≤ i + fuel → 1 ≤ i → i < 256 → ∀ {y : View}, LHead m0 s f cur a p12 p13 i y →
      Cert (scanCost m0 cur a fuel i) y (ScanAt m0 s f cur a p12 p13 (scanRes m0 cur a fuel i)) := by
  intro fuel
  induction fuel with
  | zero => intro i b h1 h2; omega
  | succ fuel ih =>
    intro i b h1 hi y h
    rw [scanCost,roundCost,scanRes]
    by_cases hc : Cand m0 cur i
    · rw [ite_eq_left hc]
      have round := cand_round h st hi hc cs (hrd i hi) (hlow i hi) fl cw nm
      by_cases hm : ksRes m0 (nameField i) a 64 0 = 1
      · have mt : Matched m0 cur a i := ⟨hc,hm⟩
        rw [ite_eq_left (Or.inl mt),Nat.add_zero,ite_eq_left mt]
        refine round.weaken fun z d => ?_
        rcases d with ⟨r0,_⟩ | ⟨_,found⟩
        · rw [hm] at r0; exact absurd r0 (by decide)
        · exact ⟨h1,hi,found⟩
      have nm' : ¬ Matched m0 cur a i := fun e => hm e.2
      rw [ite_eq_right nm']
      by_cases last : i+1 = 256
      · rw [ite_eq_left (Or.inr last),Nat.add_zero,ite_eq_left last]
        refine round.weaken fun z d => ?_
        rcases d with ⟨_,nx⟩ | ⟨r1,_⟩
        · unfold Next at nx
          rw [ite_eq_left last] at nx
          exact nx
        · exact absurd r1 hm
      · rw [ite_eq_right (fun e => e.elim nm' last),ite_eq_right last]
        refine round.bind fun z d => ?_
        rcases d with ⟨_,nx⟩ | ⟨r1,_⟩
        · unfold Next at nx
          rw [ite_eq_right last] at nx
          exact ih (i+1) (by omega) (by omega) (by omega) nx
        · exact absurd r1 hm
    · rw [ite_eq_right hc]
      have nm' : ¬ Matched m0 cur a i := fun e => hc e.1
      rw [ite_eq_right nm']
      have round := skip_round h st hi hc
      by_cases last : i+1 = 256
      · rw [ite_eq_left (Or.inr last),Nat.add_zero,ite_eq_left last]
        refine round.weaken fun z nx => ?_
        unfold Next at nx
        rw [ite_eq_left last] at nx
        exact nx
      · rw [ite_eq_right (fun e => e.elim nm' last),ite_eq_right last]
        refine round.bind fun z nx => ?_
        unfold Next at nx
        rw [ite_eq_right last] at nx
        exact ih (i+1) (by omega) (by omega) (by omega) nx

def Inodes (p : Addr) : Prop := Window 0x222ae0 (256*8296) p

structure SameScan (m m' : Ram) (a : Addr) (n : Nat) : Prop where
  inodes : Frame Inodes m m'
  name : ∀ k, k ≤ n → byteA m a k = byteA m' a k
  nul : byteA m a n = 0
  short : n < 64

variable {m m' : Ram} {b : Addr} {n i : Nat}

theorem inodes_load (fr : Frame Inodes m m') {p : Addr} {w : Nat} (lo : 0x222ae0 ≤ p.toNat)
    (hi : p.toNat + w/8 ≤ 0x4292e0) : memLoad m' p w = memLoad m p w :=
  fr.load ⟨by omega,by omega,fun _ l u => ⟨by omega,by omega⟩⟩

theorem field_toNat (hi : i < 256) {k : Nat} (hk : k < 64) :
    (nameField i + bump k).toNat = (inodeAddr i).toNat + 40 + k := by
  have e : nameField i + bump k = inodeAddr i + BitVec.ofNat 64 (40+k) := by
    unfold nameField bump
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]
  rw [e,fieldAddr_toNat hi (by omega)]
  omega

theorem inodes_id (fr : Frame Inodes m m') (hi : i < 256) : inoId m' i = inoId m i := by
  have bd := inodeAddr_bounds hi
  exact inodes_load fr (by omega) (by omega)

theorem inodes_nlink (fr : Frame Inodes m m') (hi : i < 256) : inoNlink m' i = inoNlink m i := by
  have bd := inodeAddr_bounds hi
  have e : (inodeAddr i + 28).toNat = (inodeAddr i).toNat + 28 :=
    fieldAddr_toNat hi (c := 28) (by decide)
  exact inodes_load fr (by omega) (by omega)

theorem inodes_parent (fr : Frame Inodes m m') (hi : i < 256) : inoParent m' i = inoParent m i := by
  have bd := inodeAddr_bounds hi
  have e : (inodeAddr i + 24).toNat = (inodeAddr i).toNat + 24 :=
    fieldAddr_toNat hi (c := 24) (by decide)
  exact inodes_load fr (by omega) (by omega)

theorem inodes_field (fr : Frame Inodes m m') (hi : i < 256) {k : Nat} (hk : k < 64) :
    byteA m' (nameField i) k = byteA m (nameField i) k := by
  have bd := inodeAddr_bounds hi
  have e := field_toNat hi hk
  exact inodes_load fr (by omega) (by omega)

theorem ksCost_prefix {c c' : Ram} {p q : Addr}
    (hp : ∀ k, k < 64 → byteA c p k = byteA c' p k)
    (hq : ∀ k, k ≤ n → byteA c q k = byteA c' q k) (z : byteA c q n = 0) :
    ∀ fuel k, k ≤ n → k + fuel ≤ 64 → ksCost c p q fuel k = ksCost c' p q fuel k := by
  intro fuel
  induction fuel with
  | zero => intro k _ _; rfl
  | succ fuel ih =>
    intro k hk bound
    rw [ksCost,ksCost,hp k (by omega),hq k hk]
    rcases Nat.lt_or_ge k n with lt | ge
    · rw [ih (k+1) lt (by omega)]
    · have kn : k = n := by omega
      subst kn
      have zq : byteA c' q k = 0 := (hq k hk).symm.trans z
      by_cases e : byteA c' p k = byteA c' q k
      · simp [e,zq]
      · simp [e]

theorem ksRes_prefix {c c' : Ram} {p q : Addr}
    (hp : ∀ k, k < 64 → byteA c p k = byteA c' p k)
    (hq : ∀ k, k ≤ n → byteA c q k = byteA c' q k) (z : byteA c q n = 0) :
    ∀ fuel k, k ≤ n → k + fuel ≤ 64 → ksRes c p q fuel k = ksRes c' p q fuel k := by
  intro fuel
  induction fuel with
  | zero => intro k _ _; rfl
  | succ fuel ih =>
    intro k hk bound
    rw [ksRes,ksRes,hp k (by omega),hq k hk]
    rcases Nat.lt_or_ge k n with lt | ge
    · rw [ih (k+1) lt (by omega)]
    · have kn : k = n := by omega
      subst kn
      have zq : byteA c' q k = 0 := (hq k hk).symm.trans z
      by_cases e : byteA c' p k = byteA c' q k
      · simp [e,zq]
      · simp [e]

theorem SameScan.cand (h : SameScan m m' a n) (hi : i < 256) : Cand m' cur i ↔ Cand m cur i := by
  unfold Cand
  rw [inodes_id h.inodes hi,inodes_nlink h.inodes hi,inodes_parent h.inodes hi]

theorem SameScan.ksCost (h : SameScan m m' a n) (hi : i < 256) :
    ksCost m (nameField i) a 64 0 = ksCost m' (nameField i) a 64 0 :=
  ksCost_prefix (fun _ hk => (inodes_field h.inodes hi hk).symm) h.name h.nul 64 0
    (Nat.zero_le _) (by omega)

theorem SameScan.ksRes (h : SameScan m m' a n) (hi : i < 256) :
    ksRes m (nameField i) a 64 0 = ksRes m' (nameField i) a 64 0 :=
  ksRes_prefix (fun _ hk => (inodes_field h.inodes hi hk).symm) h.name h.nul 64 0
    (Nat.zero_le _) (by omega)

theorem SameScan.matched (h : SameScan m m' a n) (hi : i < 256) :
    Matched m' cur a i ↔ Matched m cur a i := by
  unfold Matched
  rw [h.cand hi,h.ksRes hi]

theorem SameScan.round (h : SameScan m m' a n) (hi : i < 256) :
    roundCost m' cur a i = roundCost m cur a i := by
  unfold roundCost candCost skipCost
  rw [inodes_id h.inodes hi,inodes_nlink h.inodes hi,h.ksCost hi,h.ksRes hi]
  by_cases c : Cand m cur i
  · rw [ite_eq_left ((h.cand hi).mpr c),ite_eq_left c]
  · rw [ite_eq_right (fun e => c ((h.cand hi).mp e)),ite_eq_right c]

theorem SameScan.cost (h : SameScan m m' a n) :
    ∀ fuel i, i < 256 → scanCost m' cur a fuel i = scanCost m cur a fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i _; rfl
  | succ fuel ih =>
    intro i hi
    rw [scanCost,scanCost,h.round hi]
    by_cases mt : Matched m cur a i
    · rw [ite_eq_left (Or.inl ((h.matched hi).mpr mt)),ite_eq_left (Or.inl mt)]
    by_cases last : i+1 = 256
    · rw [ite_eq_left (Or.inr last),ite_eq_left (Or.inr last)]
    · rw [ite_eq_right (fun e => e.elim (fun e => mt ((h.matched hi).mp e)) last),
        ite_eq_right (fun e => e.elim mt last),ih (i+1) (by omega)]

theorem SameScan.res (h : SameScan m m' a n) :
    ∀ fuel i, i < 256 → scanRes m' cur a fuel i = scanRes m cur a fuel i := by
  intro fuel
  induction fuel with
  | zero => intro i _; rfl
  | succ fuel ih =>
    intro i hi
    rw [scanRes,scanRes]
    by_cases mt : Matched m cur a i
    · rw [ite_eq_left ((h.matched hi).mpr mt),ite_eq_left mt]
    rw [ite_eq_right (fun e => mt ((h.matched hi).mp e)),ite_eq_right mt]
    by_cases last : i+1 = 256
    · rw [ite_eq_left last,ite_eq_left last]
    · rw [ite_eq_right last,ite_eq_right last,ih (i+1) (by omega)]

end Kernel.Proofs.Direct.SlotModel.FsRun.Resolve
