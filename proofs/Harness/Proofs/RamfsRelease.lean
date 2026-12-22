import Harness.Proofs.RamfsOpen

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsMut
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}

open Code
variable {v : View}

variable {m m' : Ram} {i : Slot} {j : Nat} {a' : Word}

def BlockBounds (m : Ram) := ∀ i : Slot, ∀ j < 2048, (block m i j).toNat ≤ 2^24

def blockPtr (i : Slot) (j : Nat) := node i + num (104+4*j)

theorem blockOffset (i : Slot) (j : Nat) (h : j < 2048) :
    stride i + (num j <<< 2) + 0x222b48 = blockPtr i j := by
  have := i.isLt
  apply BitVec.eq_of_toNat_eq
  unfold blockPtr
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,stride_val,
    num_val _ (by omega),field_val i _ (by omega)]
  change (_ + 0x222b48) % 2^64 = _
  omega

theorem bpVal (i : Slot) (j : Nat) (h : j < 2048) :
    (blockPtr i j).toNat = (node i).toNat+104+4*j := by
  unfold blockPtr; rw [field_val _ _ (by omega),node_val]; omega

def bitPtr (b : U32) := (((b-1) >>> 6).setWidth 64 <<< 3) + (0x429300 : Word)

theorem bitPtrVal {b : U32} (nz : b ≠ 0) (h : b.toNat ≤ 2^24) :
    (bitPtr b).toNat = (b.toNat - 1)/64 * 8 + 0x429300 := by
  have pos : 0 < b.toNat := Nat.pos_of_ne_zero (fun e => nz (BitVec.eq_of_toNat_eq e))
  have le : (1 : U32) ≤ b := BitVec.le_def.mpr pos
  unfold bitPtr
  rw [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,BitVec.toNat_sub_of_le le]
  change ((((b.toNat-1)/64 % 2^64)*8 % 2^64) + 0x429300) % 2^64 = _
  omega

def freeWord (b : U32) (w : Word) :=
  w &&& ((0xfffffffffffffffe#64).rotateLeft (shiftCount 64 (((b-1).setWidth 64).setWidth 8)))

def freeCell (m : Ram) (i : Slot) (j : Nat) :=
  let b := block m i j
  if b = 0 then m else
    memStore (memStore m (bitPtr b) (freeWord b (memLoad m (bitPtr b) 64))) (blockPtr i j) (0#32)

def Cleared (m₀ m : Ram) (i : Slot) (j : Nat) : Prop :=
  (∀ a < 2048, block m i a = if a < j then 0 else block m₀ i a) ∧
  sameArea m₀ m (node i).toNat ((node i).toNat+104) ∧
  sameArea m₀ m 0x20d000 0x211d60 ∧ sameArea m₀ m 0x1200000 0x1600000

inductive Sweep (i : Slot) (start : Ram) : Nat → Ram → Prop where
  | begin : Sweep i start 0 start
  | next {m : Ram} {j : Nat} : Sweep i start j m → j < 2048 → Sweep i start (j+1) (freeCell m i j)

theorem Sweep.spec {start : Ram} (h : Sweep i start j m) (bd : ∀ a < 2048, (block start i a).toNat ≤ 2^24) :
    Cleared start m i j := by
  induction h with
  | begin => exact ⟨by intro a _; simp,.refl _ _ _,.refl _ _ _,.refl _ _ _⟩
  | @next m j prev lt ih =>
    obtain ⟨cells,hdr,procs,stack⟩ := ih
    have here := cells j lt
    rw [ite_eq_right (Nat.lt_irrefl j)] at here
    have bnd : (block m i j).toNat ≤ 2^24 := by rw [here]; exact bd j lt
    unfold freeCell; dsimp only
    by_cases zero : block m i j = 0
    · rw [ite_eq_left zero]
      refine ⟨?_,hdr,procs,stack⟩
      intro a ha
      by_cases eq : a = j
      · subst a; rw [zero,ite_eq_left (by omega)]
      simp only [cells a ha,show (a < j) = (a < j+1) from propext (by omega)]
    rw [ite_eq_right zero]
    have := node_val i; have := i.isLt
    have p := bpVal i j lt
    have u := bitPtrVal zero bnd
    refine ⟨?_,(hdr.trans (sameArea.store (by omega) (by omega))).trans
      (sameArea.store (by omega) (by omega)),
      (procs.trans (sameArea.store (by omega) (by omega))).trans (sameArea.store (by omega) (by omega)),
      (stack.trans (sameArea.store (by omega) (by omega))).trans (sameArea.store (by omega) (by omega))⟩
    intro a ha
    have v := bpVal i a ha
    change memLoad (memStore _ (blockPtr i j) (0#32)) (blockPtr i a) 32 = _
    by_cases eq : a = j
    · subst a; rw [memLoad_memStore _ _ (by decide) (by decide),ite_eq_left (by omega)]; rfl
    rw [awayLoad (by omega) (by omega) (by omega),awayLoad (by omega) (by omega) (by omega)]
    simp only [show (a < j+1) = (a < j) from propext (by omega)]
    exact cells a ha

theorem Sweep.bound {start : Ram} (h : Sweep i start j m) (bd : ∀ a < 2048, (block start i a).toNat ≤ 2^24)
    (lt : j < 2048) : (block m i j).toNat ≤ 2^24 := by
  rw [(h.spec bd).1 j lt,ite_eq_right (Nat.lt_irrefl j)]
  exact bd _ lt

def erased (m : Ram) (i : Slot) :=
  memStore (memStore (memStore (memStore m (node i + num 8) (0#64)) (node i) (0#64))
    (node i + num 16) (0#32)) (node i + num 40) (0#8)

def Freed (m m' : Ram) (i : Slot) := ∃ t, Sweep i m 2048 t ∧ m' = erased t i

theorem Freed.high (h : Freed m m' i) (bd : ∀ a < 2048, (block m i a).toNat ≤ 2^24) :
    sameArea m m' 0x1200000 0x1600000 ∧ sameArea m m' 0x20d000 0x211d60 ∧
    sameArea m m' ((node i).toNat+24) ((node i).toNat+36) := by
  obtain ⟨t,walk,rfl⟩ := h
  obtain ⟨_,hdr,procs,stk⟩ := walk.spec bd
  have := node_val i; have := i.isLt
  have := field_val i 8 (by decide); have := field_val i 16 (by decide); have := field_val i 40 (by decide)
  refine ⟨?_,?_,?_⟩
  all_goals
    unfold erased
    refine sameArea.trans (sameArea.trans (sameArea.trans (sameArea.trans ?_
      (sameArea.store (by omega) (by omega))) (sameArea.store (by omega) (by omega)))
      (sameArea.store (by omega) (by omega))) (sameArea.store (by omega) (by omega))
  · exact stk
  · exact procs
  · exact restrictArea hdr _ _ (by omega) (by omega)

theorem plusZero (p : Word) : p + 0 = p := BitVec.add_zero _
theorem startAddr (i : Slot) : stride i + 0x222ae0 = node i :=
  (stride_field i 0 (by decide)).trans (plusZero _)

private theorem unlinkCell (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204a43)
    (base : v.g 2 = stride i) (cur : v.g 7 = num j) (lt : j < 2048)
    (bd : (block v.ram i j).toNat ≤ 2^24) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204a37 ∧ w.ram = freeCell v.ram i j ∧
      w.g 7 = num j ∧ w.g 0 = v.g 0 ∧ w.g 2 = v.g 2 ∧ w.g 4 = v.g 4 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 ∧ w.g 6 = v.g 6 := by
  have p := blockOffset i j lt
  have s := s.castReg 2 (stride i) base
  have s := s.castReg 7 (num j) cur
  have s := s.next o i204a43 pc (by
    change Readable _ (stride i + (num j <<< 2) + 0x222b48) 4
    rw [p]; exact s.readNode room i (104+4*j) 4 (by omega))
  let b := block v.ram i j
  have s := s.castReg 1 (b.setWidth 64) (congrArg (fun x => (memLoad v.ram x 32).setWidth 64) p)
  have s := s.next o i204a4a rfl trivial
  have s := s.next o i204a4c rfl rfl
  have test := s.branch (if b = 0 then 0x204a37 else 0x204a4e) (by
    change (if ((b.setWidth 64).setWidth 32 &&& (b.setWidth 64).setWidth 32 == 0) then 0x204a37 else 0x204a4e) = _
    simp only [lo_of_setWidth64,BitVec.and_self,beq_iff_eq])
  by_cases hit : b = 0
  · rw [ite_eq_left hit] at test
    exact ⟨_,_,s,test,(ite_eq_left hit).symm,rfl,rfl,base.symm,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right hit] at test
  have a := bitPtrVal hit bd
  have bound : b.toNat ≤ 2^24 := bd
  have s := s.next o i204a4e test trivial
  have s := s.castReg 1 ((b-1).setWidth 64) (by
    change (((b.setWidth 64).setWidth 32 - 1).setWidth 64) = _
    rw [lo_of_setWidth64])
  have s := s.next o i204a50 rfl trivial
  have s := s.next o i204a57 rfl trivial
  have s := s.next o i204a5a rfl trivial
  have s := s.castReg 1 (((b-1) >>> 6).setWidth 64) (by
    change ((((b-1).setWidth 64).setWidth 32 >>> 6).setWidth 64) = _
    rw [lo_of_setWidth64])
  have s := s.next o i204a5d rfl (s.writeFS room (bitPtr b) 8 (by omega) (by omega))
  let mm := memStore v.ram (bitPtr b) (freeWord b (memLoad v.ram (bitPtr b) 64))
  have s := s.castRam mm rfl
  have s := s.next o i204a65 rfl (by
    change WritableBytes _ (stride i + (num j <<< 2) + 0x222b48) 4 _
    rw [p]; exact s.writeNode room i (104+4*j) 4 (by omega))
  have s := s.next o i204a70 rfl trivial
  refine ⟨_,_,s,rfl,?_,rfl,rfl,base.symm,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact (congrArg (fun x => memStore mm x (0#32)) p).trans (ite_eq_right hit).symm

private theorem unlinkWalk (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (fuel : Nat) (eq : j+fuel = 2048) (lt : j < 2048)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204a43)
    (base : v.g 2 = stride i) (cur : v.g 7 = num j)
    (walk : Sweep i m j v.ram) (bd : ∀ a < 2048, (block m i a).toNat ≤ 2^24) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204a7e ∧ Sweep i m 2048 w.ram ∧
      w.g 0 = v.g 0 ∧ w.g 2 = v.g 2 ∧ w.g 4 = v.g 4 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 ∧ w.g 6 = v.g 6 := by
  induction fuel generalizing l v j with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,w,s,pc,mem,cx,r0,r2,r4,r12,r13,r14,r15,r6⟩ :=
      unlinkCell o room s pc base cur lt (walk.bound bd lt)
    have step : Sweep i m (j+1) w.ram := mem.symm ▸ walk.next lt
    have s := s.next o i204a37 pc trivial
    have s := s.next o i204a3a rfl trivial
    have s := s.next o i204a41 rfl rfl
    have inc : w.g 7+1 = num (j+1) := by rw [cx]; exact (BitVec.ofNat_add _ _).symm
    have br := s.branch (if j+1 = 2048 then 0x204a7e else 0x204a43) (by
      change (if condHolds 4 (cmpSpec (w.g 7+1) (2048#64)) then 0x204a7e else 0x204a43) = _
      rw [inc,condHolds_4,cmpSpec_ZF]
      by_cases last : j+1 = 2048
      · rw [last]; decide
      have ne : num (j+1) ≠ 2048#64 := by
        intro e; have h := congrArg BitVec.toNat e
        rw [num_val _ (by omega)] at h; exact last h
      rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right last]; rfl)
    by_cases last : j+1 = 2048
    · rw [ite_eq_left last] at br; rw [last] at step
      exact ⟨_,_,s,br,step,r0,r2,r4,r12,r13,r14,r15,r6⟩
    rw [ite_eq_right last] at br
    obtain ⟨_,_,s,p,fin,y0,y2,y4,y12,y13,y14,y15,y6⟩ :=
      ih (j := j+1) (by omega) (by omega) s br (r2.trans base) inc step
    exact ⟨_,_,s,p,fin,y0.trans r0,y2.trans r2,y4.trans r4,y12.trans r12,y13.trans r13,y14.trans r14,y15.trans r15,y6.trans r6⟩

theorem unlinkFree (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204a2c)
    (base : v.g 2 = stride i) (nd : v.g 0 = node i)
    (bd : ∀ a < 2048, (block v.ram i a).toNat ≤ 2^24) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204a9d ∧ Freed v.ram w.ram i ∧
      w.g 4 = v.g 4 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 := by
  have s := s.castReg 2 (stride i) base
  have s := s.next o i204a2c pc trivial
  have s := s.next o i204a33 rfl trivial
  have s := s.next o i204a35 rfl trivial
  obtain ⟨_,w,s,pc,fin,r0,r2,r4,r12,r13,r14,r15,r6⟩ :=
    unlinkWalk (m := v.ram) (j := 0) (i := i) o room 2048 rfl (by decide) s rfl rfl (xorLow (v.g 7)) .begin bd
  have s := s.castReg 2 (stride i) r2
  have s := s.castReg 0 (node i) (r0.trans nd)
  have s := s.castReg 6 (node i + num 16) (r6.trans (stride_field i 16 (by decide)))
  have s := s.next o i204a7e pc (writeAt s room i 8 8 (by decide))
  have s := s.next o i204a89 rfl (by change WritableBytes _ (node i + 0) 8 _; rw [plusZero]; simpa only [show num 0 = 0 by rfl,plusZero] using s.writeNode room i 0 8 (by decide))
  have s := s.next o i204a90 rfl (by change WritableBytes _ (node i + num 16 + 0) 4 _; rw [plusZero]; exact s.writeNode room i 16 4 (by decide))
  have s := s.next o i204a96 rfl (writeAt s room i 40 1 (by decide))
  refine ⟨_,_,s,rfl,⟨w.ram,fin,?_⟩,r4,r12,r13,r14,r15⟩
  change memStore (memStore (memStore (memStore w.ram (stride i + 0x222ae8) (0#64))
    (node i + 0) (0#64)) (node i + num 16 + 0) (0#32)) (stride i + 0x222b08) (0#8) = _
  rw [show stride i + 0x222ae8 = node i + num 8 from stride_field i 8 (by decide),
    show stride i + 0x222b08 = node i + num 40 from stride_field i 40 (by decide),
    plusZero,plusZero]
  rfl

private theorem chdirCell (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204e0c)
    (base : v.g 0 = stride i) (cur : v.g 6 = num j) (lt : j < 2048)
    (bd : (block v.ram i j).toNat ≤ 2^24) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204e00 ∧ w.ram = freeCell v.ram i j ∧
      w.g 6 = num j ∧ w.g 0 = v.g 0 ∧ w.g 2 = v.g 2 ∧ w.g 4 = v.g 4 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 := by
  have p := blockOffset i j lt
  have s := s.castReg 0 (stride i) base
  have s := s.castReg 6 (num j) cur
  have s := s.next o i204e0c pc (by
    change Readable _ (stride i + (num j <<< 2) + 0x222b48) 4
    rw [p]; exact s.readNode room i (104+4*j) 4 (by omega))
  let b := block v.ram i j
  have s := s.castReg 1 (b.setWidth 64) (congrArg (fun x => (memLoad v.ram x 32).setWidth 64) p)
  have s := s.next o i204e13 rfl trivial
  have s := s.next o i204e15 rfl rfl
  have test := s.branch (if b = 0 then 0x204e00 else 0x204e17) (by
    change (if ((b.setWidth 64).setWidth 32 &&& (b.setWidth 64).setWidth 32 == 0) then 0x204e00 else 0x204e17) = _
    simp only [lo_of_setWidth64,BitVec.and_self,beq_iff_eq])
  by_cases hit : b = 0
  · rw [ite_eq_left hit] at test
    exact ⟨_,_,s,test,(ite_eq_left hit).symm,rfl,base.symm,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [ite_eq_right hit] at test
  have a := bitPtrVal hit bd
  have bound : b.toNat ≤ 2^24 := bd
  have s := s.next o i204e17 test trivial
  have s := s.castReg 1 ((b-1).setWidth 64) (by
    change (((b.setWidth 64).setWidth 32 - 1).setWidth 64) = _
    rw [lo_of_setWidth64])
  have s := s.next o i204e19 rfl trivial
  have s := s.next o i204e20 rfl trivial
  have s := s.next o i204e23 rfl trivial
  have s := s.castReg 1 (((b-1) >>> 6).setWidth 64) (by
    change ((((b-1).setWidth 64).setWidth 32 >>> 6).setWidth 64) = _
    rw [lo_of_setWidth64])
  have s := s.next o i204e26 rfl (s.writeFS room (bitPtr b) 8 (by omega) (by omega))
  let mm := memStore v.ram (bitPtr b) (freeWord b (memLoad v.ram (bitPtr b) 64))
  have s := s.castRam mm rfl
  have s := s.next o i204e2e rfl (by
    change WritableBytes _ (stride i + (num j <<< 2) + 0x222b48) 4 _
    rw [p]; exact s.writeNode room i (104+4*j) 4 (by omega))
  have s := s.next o i204e39 rfl trivial
  refine ⟨_,_,s,rfl,?_,rfl,base.symm,rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact (congrArg (fun x => memStore mm x (0#32)) p).trans (ite_eq_right hit).symm

private theorem chdirWalk (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (fuel : Nat) (eq : j+fuel = 2048) (lt : j < 2048)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204e0c)
    (base : v.g 0 = stride i) (cur : v.g 6 = num j)
    (walk : Sweep i m j v.ram) (bd : ∀ a < 2048, (block m i a).toNat ≤ 2^24) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204e47 ∧ Sweep i m 2048 w.ram ∧
      w.g 0 = v.g 0 ∧ w.g 2 = v.g 2 ∧ w.g 4 = v.g 4 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 := by
  induction fuel generalizing l v j with
  | zero => omega
  | succ n ih =>
    obtain ⟨_,w,s,pc,mem,cx,r0,r2,r4,r12,r13,r14,r15⟩ :=
      chdirCell o room s pc base cur lt (walk.bound bd lt)
    have step : Sweep i m (j+1) w.ram := mem.symm ▸ walk.next lt
    have s := s.next o i204e00 pc trivial
    have s := s.next o i204e03 rfl trivial
    have s := s.next o i204e0a rfl rfl
    have inc : w.g 6+1 = num (j+1) := by rw [cx]; exact (BitVec.ofNat_add _ _).symm
    have br := s.branch (if j+1 = 2048 then 0x204e47 else 0x204e0c) (by
      change (if condHolds 4 (cmpSpec (w.g 6+1) (2048#64)) then 0x204e47 else 0x204e0c) = _
      rw [inc,condHolds_4,cmpSpec_ZF]
      by_cases last : j+1 = 2048
      · rw [last]; decide
      have ne : num (j+1) ≠ 2048#64 := by
        intro e; have h := congrArg BitVec.toNat e
        rw [num_val _ (by omega)] at h; exact last h
      rw [beq_eq_false_iff_ne.mpr ne,ite_eq_right last]; rfl)
    by_cases last : j+1 = 2048
    · rw [ite_eq_left last] at br; rw [last] at step
      exact ⟨_,_,s,br,step,r0,r2,r4,r12,r13,r14,r15⟩
    rw [ite_eq_right last] at br
    obtain ⟨_,_,s,p,fin,y0,y2,y4,y12,y13,y14,y15⟩ :=
      ih (j := j+1) (by omega) (by omega) s br (r0.trans base) inc step
    exact ⟨_,_,s,p,fin,y0.trans r0,y2.trans r2,y4.trans r4,y12.trans r12,y13.trans r13,y14.trans r14,y15.trans r15⟩

theorem chdirFree (o : Ordinary r) (room : Room (r.state k).cpu.external sp)
    (s : Path r k l root sp P v) (pc : v.pc = 0x204dfc)
    (base : v.g 0 = stride i) (nd : v.g 2 = node i)
    (bd : ∀ a < 2048, (block v.ram i a).toNat ≤ 2^24) :
    ∃ u w, Path r k u root sp P w ∧ w.pc = 0x204e6a ∧ Freed v.ram w.ram i ∧
      w.g 4 = v.g 4 ∧ w.g 12 = v.g 12 ∧ w.g 13 = v.g 13 ∧ w.g 14 = v.g 14 ∧ w.g 15 = v.g 15 := by
  have s := s.castReg 0 (stride i) base
  have s := s.next o i204dfc pc trivial
  have s := s.next o i204dfe rfl trivial
  obtain ⟨_,w,s,pc,fin,r0,r2,r4,r12,r13,r14,r15⟩ :=
    chdirWalk (m := v.ram) (j := 0) (i := i) o room 2048 rfl (by decide) s rfl rfl (xorLow (v.g 6)) .begin bd
  have s := s.castReg 0 (stride i) r0
  have s := s.castReg 2 (node i) (r2.trans nd)
  have s := s.next o i204e47 pc (writeAt s room i 8 8 (by decide))
  have s := s.next o i204e52 rfl (by change WritableBytes _ (node i + 0) 8 _; rw [plusZero]; simpa only [show num 0 = 0 by rfl,plusZero] using s.writeNode room i 0 8 (by decide))
  have s := s.next o i204e59 rfl (writeAt s room i 16 4 (by decide))
  have s := s.next o i204e63 rfl (writeAt s room i 40 1 (by decide))
  refine ⟨_,_,s,rfl,⟨w.ram,fin,?_⟩,r4,r12,r13,r14,r15⟩
  change memStore (memStore (memStore (memStore w.ram (stride i + 0x222ae8) (0#64))
    (node i + 0) (0#64)) (stride i + 0x222af0) (0#32)) (stride i + 0x222b08) (0#8) = _
  rw [show stride i + 0x222ae8 = node i + num 8 from stride_field i 8 (by decide),
    show stride i + 0x222b08 = node i + num 40 from stride_field i 40 (by decide),
    plusZero,show stride i + 0x222af0 = node i + num 16 from stride_field i 16 (by decide)]
  rfl

end RamfsMut
end JobChannel.HTTPS.Agent.Low
