import Harness.Proofs.NicAdminOps

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicAdmin
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {root : Word} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p : Word} {r : KernelRun}
open Device
variable {k : Nat}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (StackPart)
variable {l u : Nat} {sp ret : Word}
open NicSys

def Command (r : KernelRun) (k : Nat) (sp : Word) (sq : Bool) :=
  D r k (sp-72) 16 = 0 ∧ D r k (sp-70) 8 = (if sq then 2 else 4) ∧
  if sq then
    D r k (sp-69) 8 = 0 ∧ D r k (sp-68) 32 = 0x200000 ∧
    D r k (sp-16) 64 = 0 ∧ D r k (sp-24) 64 = 0 ∧ D r k (sp-32) 64 = 0 ∧
    D r k (sp-40) 64 = 0 ∧ D r k (sp-48) 64 = 0 ∧ D r k (sp-56) 64 = 0 ∧ D r k (sp-64) 64 = 0
  else
    D r k (sp-69) 64 = 0 ∧ D r k (sp-61) 64 = 0 ∧ D r k (sp-53) 64 = 0 ∧
    D r k (sp-45) 64 = 0 ∧ D r k (sp-37) 64 = 0 ∧ D r k (sp-29) 64 = 0 ∧
    D r k (sp-21) 64 = 0 ∧ D r k (sp-13) 40 = 0

def resume (sq : Bool) : Word := if sq then 0x20a0bd else 0x20a122

structure AdminCall (r : KernelRun) (k : Nat) (root sp : Word) (sq : Bool) : Prop where
  dest : Reached r k root 0x209d70
  ptr : R r k 4 = sp-144
  top : D r k (sp-144) 64 = resume sq
  bp : R r k 5 = sp-8
  cmd : R r k 7 = sp-72
  reply : R r k 6 = sp-136
  timeout : R r k 2 = 10000000
  polls : R r k 1 = 1000000
  lo : stackFloor + 0x100 ≤ sp.toNat
  hi : sp.toNat+8 ≤ 0x1600000
  image : Command r k sp sq

def AdminIO (x : Word) := fields 0x62a9e0 2 x ∨ fields 0x1601000 2048 x ∨ fields 0xa800002c 4 x

def AdminMask (sp x : Word) :=
  StackPart (sp-144) x ∨ fields (sp-136) 64 x ∨ fields (sp-72) 2 x ∨
    fields (sp-69) 1 x ∨ AdminIO x

variable {sq ok : Bool} {tail : H} {start : Word} {fuel : Nat}

abbrev aqTail : Word := 0x62a9e0
def index (tail : H) : Word := (tail.setWidth 32 &&& 31).setWidth 64
def owner (tail : H) := boolWord (decide (tail.setWidth 8 &&& 32 = 0))
def offset (tail : H) := ((index tail).setWidth 32 <<< 6).setWidth 64
def aq (tail : H) : Word := 0x1601000 + offset tail
def acq (tail : H) : Word := 0x1602000 + offset tail
def flagByte (tail : H) (b : Byte) := (b &&& 0xfe) + (owner tail).setWidth 8

theorem indexBound (tail : H) : (index tail).toNat < 32 := by
  unfold index
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,show (31 : B).toNat = 31 from rfl]
  have : (tail.setWidth 32).toNat &&& 31 ≤ 31 := Nat.and_le_right
  omega

theorem slotBounds (tail : H) :
    0x1601000 ≤ (aq tail).toNat ∧ (aq tail).toNat + 64 ≤ 0x1601800 ∧
    0x1602000 ≤ (acq tail).toNat ∧ (acq tail).toNat + 64 ≤ 0x1602800 := by
  have := indexBound tail
  simp only [aq,acq,offset,BitVec.toNat_add,BitVec.toNat_setWidth,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,show (0x1601000 : Word).toNat = 0x1601000 from rfl,
    show (0x1602000 : Word).toNat = 0x1602000 from rfl]
  omega

private theorem stepTail (r : KernelRun) (k : Nat) :
    ((((D r k aqTail 32).setWidth 64).setWidth 32 + 1).setWidth 64).setWidth 16 =
      D r k aqTail 16 + 1 := by
  have h := X86Proofs.Refine.extractLsb'_memLoad (M r k) aqTail (n := 32) 0 16
    (by decide) (by decide) (by decide)
  rw [show aqTail + BitVec.ofNat 64 (0 / 8) = aqTail from BitVec.add_zero _] at h
  unfold D
  rw [←h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.extractLsb'_toNat,
    show (1 : B).toNat = 1 from rfl,show (1 : H).toNat = 1 from rfl]
  simp [Nat.shiftRight_eq_div_pow]
  <;> omega

private theorem offset_or (tail : H) : offset tail ||| 0x1601000 = aq tail := by
  have slots : ∀ i : Fin 32,
      let v := (BitVec.ofNat 32 i.val <<< 6).setWidth 64
      v ||| 0x1601000 = 0x1601000 + v := by decide +kernel
  have eq := slots ⟨(index tail).toNat,indexBound tail⟩
  exact eq

private theorem flagUpdate (b : Byte) (v : Word) :
    (((mergeGPR 8 ((b.setWidth 64).setWidth 8 &&& 0xfe) (b.setWidth 64)).setWidth 32 +
      v.setWidth 32).setWidth 64).setWidth 8 = (b &&& 0xfe) + v.setWidth 8 := by
  rw [narrow _ (by decide), BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_setWidth (by decide),
      BitVec.setWidth_setWidth (by decide),mergeByte,BitVec.setWidth_setWidth (by decide),BitVec.setWidth_eq]

def Work (sp x : Word) :=
  StackPart (sp-192) x ∨ fields (sp-136) 64 x ∨ fields (sp-72) 2 x ∨
    fields (sp-69) 1 x ∨ AdminIO x

private structure SavedFrame (r : KernelRun) (k l : Nat) (sp : Word) : Prop where
  bx : D r l (sp-192) 64 = R r k 3
  r12 : D r l (sp-184) 64 = R r k 12
  r13 : D r l (sp-176) 64 = R r k 13
  r14 : D r l (sp-168) 64 = R r k 14
  r15 : D r l (sp-160) 64 = R r k 15
  bp : D r l (sp-152) 64 = R r k 5

private structure Local (r : KernelRun) (k : Nat) (sp : Word) : Prop where
  ptr : R r k 4 = sp-216
  bp : R r k 5 = sp-152

private theorem enter (o : Ordinary r) (env : Env r root) (c : AdminCall r k root sp sq) :
    Reached r (k+8) root 0x209d81 ∧ Trace r k (k+8) (StackPart (sp-144)) ∧
    SavedFrame r k (k+8) sp ∧ Local r (k+8) sp ∧ R r (k+8) 7 = sp-72 ∧
    R r (k+8) 6 = sp-136 ∧ R r (k+8) 2 = 10000000 ∧ R r (k+8) 1 = 1000000 := by
  have stackMin := stackFloor_min
  have lo := c.lo
  have hi := c.hi
  have off144 : (sp-144).toNat = sp.toNat-144 := subNat sp 144 (by omega)
  have off152 : (sp-152).toNat = sp.toNat-152 := subNat sp 152 (by omega)
  have off160 : (sp-160).toNat = sp.toNat-160 := subNat sp 160 (by omega)
  have off168 : (sp-168).toNat = sp.toNat-168 := subNat sp 168 (by omega)
  have off176 : (sp-176).toNat = sp.toNat-176 := subNat sp 176 (by omega)
  have off184 : (sp-184).toNat = sp.toNat-184 := subNat sp 184 (by omega)
  have off192 : (sp-192).toNat = sp.toNat-192 := subNat sp 192 (by omega)
  obtain ⟨a0,t0⟩ := op209d70 o c.dest (a := sp-152) (by rw [c.ptr,BitVec.sub_sub]; rfl)
    (env.cell c.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  have a1 := op209d71 o a0.dest
  obtain ⟨a2,t2⟩ := op209d74 o a1.dest (a := sp-160) (by rw [a1.other 4 (by decide),pushPtr a0,BitVec.sub_sub]; rfl)
    (env.cell a1.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  obtain ⟨a3,t3⟩ := op209d76 o a2.dest (a := sp-168) (by rw [pushPtr a2,BitVec.sub_sub]; rfl)
    (env.cell a2.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  obtain ⟨a4,t4⟩ := op209d78 o a3.dest (a := sp-176) (by rw [pushPtr a3,BitVec.sub_sub]; rfl)
    (env.cell a3.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  obtain ⟨a5,t5⟩ := op209d7a o a4.dest (a := sp-184) (by rw [pushPtr a4,BitVec.sub_sub]; rfl)
    (env.cell a4.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  obtain ⟨a6,t6⟩ := op209d7c o a5.dest (a := sp-192) (by rw [pushPtr a5,BitVec.sub_sub]; rfl)
    (env.cell a5.dest (by unfold AdminPC; decide) _ (by omega) (by omega))
  have a7 := op209d7d o a6.dest
  have tr : Trace r k (k+8) (StackPart (sp-144)) := by
    apply (((((((t0.join a1.trace).join t2).join t3).join t4).join t5).join t6).join a7.trace).allow
    intro x hx
    simp [noneAt,octets] at hx
    unfold StackPart
    omega
  refine ⟨a7.dest,tr,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩,?_,?_,?_,?_⟩
  · have same := a7.trace.load o (sp-192) 64 (by omega)
      (by intro x hx; unfold fields at hx; simp [noneAt] <;> omega)
    refine same.trans (a6.top.trans ?_)
    rw [pushRegs a5 3 (by decide),pushRegs a4 3 (by decide),pushRegs a3 3 (by decide),pushRegs a2 3 (by decide),
      a1.other 3 (by decide),pushRegs a0 3 (by decide)]
  · have same := (t6.join a7.trace).load o (sp-184) 64 (by omega)
      (by intro x hx; unfold fields at hx; simp [noneAt,octets] <;> omega)
    refine same.trans (a5.top.trans ?_)
    rw [pushRegs a4 12 (by decide),pushRegs a3 12 (by decide),pushRegs a2 12 (by decide),a1.other 12 (by decide),
      pushRegs a0 12 (by decide)]
  · have same := ((t5.join t6).join a7.trace).load o (sp-176) 64 (by omega)
      (by intro x hx; unfold fields at hx; simp [noneAt,octets] <;> omega)
    refine same.trans (a4.top.trans ?_)
    rw [pushRegs a3 13 (by decide),pushRegs a2 13 (by decide),a1.other 13 (by decide),pushRegs a0 13 (by decide)]
  · have same := (((t4.join t5).join t6).join a7.trace).load o (sp-168) 64 (by omega)
      (by intro x hx; unfold fields at hx; simp [noneAt,octets] <;> omega)
    refine same.trans (a3.top.trans ?_)
    rw [pushRegs a2 14 (by decide),a1.other 14 (by decide),pushRegs a0 14 (by decide)]
  · have same := ((((t3.join t4).join t5).join t6).join a7.trace).load o (sp-160) 64 (by omega)
      (by intro x hx; unfold fields at hx; simp [noneAt,octets] <;> omega)
    refine same.trans (a2.top.trans ?_)
    rw [a1.other 15 (by decide),pushRegs a0 15 (by decide)]
  · have same := ((((((a1.trace.join t2).join t3).join t4).join t5).join t6).join a7.trace).load o (sp-152) 64 (by omega)
      (by intro x hx; unfold fields at hx; simp [noneAt,octets] <;> omega)
    exact same.trans a0.top

  · rw [a7.val,pushPtr a6,BitVec.sub_sub]; rfl
  · rw [a7.other 5 (by decide),pushRegs a6 5 (by decide),pushRegs a5 5 (by decide),pushRegs a4 5 (by decide),
      pushRegs a3 5 (by decide),pushRegs a2 5 (by decide),a1.val,pushPtr a0]
  · rw [a7.other 7 (by decide),pushRegs a6 7 (by decide),pushRegs a5 7 (by decide),pushRegs a4 7 (by decide),
      pushRegs a3 7 (by decide),pushRegs a2 7 (by decide),a1.other 7 (by decide),pushRegs a0 7 (by decide),
      c.cmd]
  · rw [a7.other 6 (by decide),pushRegs a6 6 (by decide),pushRegs a5 6 (by decide),pushRegs a4 6 (by decide),
      pushRegs a3 6 (by decide),pushRegs a2 6 (by decide),a1.other 6 (by decide),pushRegs a0 6 (by decide),
      c.reply]

  · rw [a7.other 2 (by decide),pushRegs a6 2 (by decide),pushRegs a5 2 (by decide),pushRegs a4 2 (by decide),
      pushRegs a3 2 (by decide),pushRegs a2 2 (by decide),a1.other 2 (by decide),pushRegs a0 2 (by decide),
      c.timeout]

  · rw [a7.other 1 (by decide),pushRegs a6 1 (by decide),pushRegs a5 1 (by decide),pushRegs a4 1 (by decide),
      pushRegs a3 1 (by decide),pushRegs a2 1 (by decide),a1.other 1 (by decide),pushRegs a0 1 (by decide),
      c.polls]

private structure Header (r : KernelRun) (k : Nat) (sp : Word) (tail : H) : Prop extends Local r k sp where
  cmd : R r k 7 = sp-72
  idx : R r k 13 = index tail
  phase : R r k 3 = owner tail
  base : R r k 6 = 0x1601000
  reply : R r k 12 = sp-136
  polls : R r k 14 = 1000000
  timeout : R r k 15 = 10000000

private theorem header (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209d81)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (b : Local r k sp)
    (cmd : R r k 7 = sp-72) (reply : R r k 6 = sp-136)
    (timeout : R r k 2 = 10000000) (polls : R r k 1 = 1000000) (ht : D r k aqTail 16 = tail) :
    Reached r (k+15) root 0x209db3 ∧ Header r (k+15) sp tail ∧
    Trace r k (k+15) (fun x => fields (sp-72) 2 x ∨ fields (sp-69) 1 x) ∧
    D r (k+15) (sp-69) 8 = flagByte tail (D r k (sp-69) 8) ∧
    StoreAt r (k+10) (sp-72) ((index tail).setWidth 16) ∧
    StoreAt r (k+14) (sp-69) (flagByte tail (D r k (sp-69) 8)) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have off69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  have off72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
  have s209d81 := op209d81 o h
  have s209d84 := op209d84 o s209d81.dest
  have s209d87 := op209d87 o s209d84.dest
  have s209d8a := op209d8a o s209d87.dest
  have s209d8f := op209d8f o s209d8a.dest rfl (env.live s209d8a.dest (by unfold AdminPC; decide) _ _ (by unfold Region; decide))
    ((noLoad (((s209d81.trace.trans s209d84.trace).trans s209d87.trace).trans s209d8a.trace) o _ _ (by decide)).trans ht)
  have s209d96 := op209d96 o s209d8f.dest
  have s209d99 := op209d99 o s209d96.dest
  have s209d9d := op209d9d o s209d99.dest
  obtain ⟨s209d9f,g209d9f⟩ := op209d9f o s209d9d.dest
  have s209da1 := op209da1 o s209d9f.dest
  have idx : R r (k+10) 13 = index tail := by
    rw [s209da1.other 13 (by decide),s209d9f.regs 13,s209d9d.other 13 (by decide),s209d99.val,s209d96.val,s209d8f.val,
      narrow _ (by decide),narrow _ (by decide)]
    rfl
  have phase : R r (k+10) 3 = owner tail := by
    rw [s209da1.val,g209d9f,s209d9f.regs 3,s209d9d.val,
      s209d9d.other 0 (by decide),s209d99.other 0 (by decide),s209d96.other 0 (by decide),
      s209d8f.val,narrow _ (by decide)]
    exact setWord _
  have di : R r (k+10) 7 = sp-72 := ((s209da1.other 7 (by decide)).trans ((s209d9f.regs 7).trans ((s209d9d.other 7 (by decide)).trans ((s209d99.other 7 (by decide)).trans ((s209d96.other 7 (by decide)).trans ((s209d8f.other 7 (by decide)).trans ((s209d8a.other 7 (by decide)).trans ((s209d87.other 7 (by decide)).trans ((s209d84.other 7 (by decide)).trans ((s209d81.other 7 (by decide)).trans (cmd)))))))))))
  have s209da4 := op209da4 o s209da1.dest (a := sp-72)
    (by rw [di]; exact BitVec.add_zero _)
    (env.wr s209da1.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have pre := (((((((((s209d81.trace.trans s209d84.trace).trans s209d87.trace).trans s209d8a.trace).trans s209d8f.trace).trans s209d96.trace).trans s209d99.trace).trans s209d9d.trace).trans s209d9f.trace).trans s209da1.trace).beforeStep s209da4.trace
  have old := pre.load o (sp-69) 8 (by omega) (by unfold fields; omega)
  have s209da8 := op209da8 o s209da4.dest (a := sp-69)
    (by rw [s209da4.regs 7,di,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live s209da4.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) old
  have s209dac := op209dac o s209da8.dest
  have s209dae := op209dae o s209dac.dest
  have s209db0 := op209db0 o s209dae.dest (a := sp-69)
    (by rw [s209dae.other 7 (by decide),s209dac.other 7 (by decide),s209da8.other 7 (by decide),s209da4.regs 7,di,
          BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr s209dae.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have flagsVal : (R r (k+14) 0).setWidth 8 = flagByte tail (D r k (sp-69) 8) := by
    rw [s209dae.val,s209dac.val,s209da8.val,s209dac.other 3 (by decide),s209da8.other 3 (by decide),
      s209da4.regs 3,phase,flagUpdate]
    rfl
  refine ⟨s209db0.dest,⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,
    (pre.afterStep ((s209da8.trace.trans s209dac.trace).trans s209dae.trace)).join s209db0.trace,
    (s209db0.load (by omega) (by decide) (by decide)).trans flagsVal,?_,?_⟩
  · rw [s209db0.regs 4,s209dae.other 4 (by decide),s209dac.other 4 (by decide),s209da8.other 4 (by decide),
      s209da4.regs 4,s209da1.other 4 (by decide),s209d9f.regs 4,s209d9d.other 4 (by decide),s209d99.other 4 (by decide),
      s209d96.other 4 (by decide),s209d8f.other 4 (by decide),s209d8a.other 4 (by decide),s209d87.other 4 (by decide),
      s209d84.other 4 (by decide),s209d81.other 4 (by decide),b.ptr]
  · rw [s209db0.regs 5,s209dae.other 5 (by decide),s209dac.other 5 (by decide),s209da8.other 5 (by decide),
      s209da4.regs 5,s209da1.other 5 (by decide),s209d9f.regs 5,s209d9d.other 5 (by decide),s209d99.other 5 (by decide),
      s209d96.other 5 (by decide),s209d8f.other 5 (by decide),s209d8a.other 5 (by decide),s209d87.other 5 (by decide),
      s209d84.other 5 (by decide),s209d81.other 5 (by decide),b.bp]
  · rw [s209db0.regs 7,s209dae.other 7 (by decide),s209dac.other 7 (by decide),s209da8.other 7 (by decide),
      s209da4.regs 7,di]
  · rw [s209db0.regs 13,s209dae.other 13 (by decide),s209dac.other 13 (by decide),s209da8.other 13 (by decide),
      s209da4.regs 13,idx]
  · rw [s209db0.regs 3,s209dae.other 3 (by decide),s209dac.other 3 (by decide),s209da8.other 3 (by decide),
      s209da4.regs 3,phase]
  · rw [s209db0.regs 6,s209dae.other 6 (by decide),s209dac.other 6 (by decide),s209da8.other 6 (by decide),
      s209da4.regs 6,s209da1.other 6 (by decide),s209d9f.regs 6,s209d9d.other 6 (by decide),s209d99.other 6 (by decide),
      s209d96.other 6 (by decide),s209d8f.other 6 (by decide),s209d8a.val]
  · rw [s209db0.regs 12,s209dae.other 12 (by decide),s209dac.other 12 (by decide),s209da8.other 12 (by decide),
      s209da4.regs 12,s209da1.other 12 (by decide),s209d9f.regs 12,s209d9d.other 12 (by decide),
      s209d99.other 12 (by decide),s209d96.other 12 (by decide),s209d8f.other 12 (by decide),
      s209d8a.other 12 (by decide),s209d87.val,s209d84.other 6 (by decide),s209d81.other 6 (by decide),reply]
  · rw [s209db0.regs 14,s209dae.other 14 (by decide),s209dac.other 14 (by decide),s209da8.other 14 (by decide),
      s209da4.regs 14,s209da1.other 14 (by decide),s209d9f.regs 14,s209d9d.other 14 (by decide),
      s209d99.other 14 (by decide),s209d96.other 14 (by decide),s209d8f.other 14 (by decide),
      s209d8a.other 14 (by decide),s209d87.other 14 (by decide),s209d84.other 14 (by decide),s209d81.val,polls]; rfl
  · rw [s209db0.regs 15,s209dae.other 15 (by decide),s209dac.other 15 (by decide),s209da8.other 15 (by decide),
      s209da4.regs 15,s209da1.other 15 (by decide),s209d9f.regs 15,s209d9d.other 15 (by decide),
      s209d99.other 15 (by decide),s209d96.other 15 (by decide),s209d8f.other 15 (by decide),
      s209d8a.other 15 (by decide),s209d87.other 15 (by decide),s209d84.val,s209d81.other 2 (by decide),timeout]
  · rw [←idx]; exact s209da4.issue
  · rw [←flagsVal]; exact s209db0.issue

private structure CopyRegs (r : KernelRun) (k : Nat) (sp : Word) (tail : H) : Prop extends Header r k sp tail where
  dst : R r k 0 = aq tail

def AQ (x : Word) := fields 0x1601000 2048 x

private theorem beginCopy (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209db3)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (b : Header r k sp tail) :
    Reached r (k+8) root 0x209de0 ∧ CopyRegs r (k+8) sp tail ∧ R r (k+8) 1 = 1 ∧
    Trace r k (k+8) AQ ∧
    StoreAt r (k+2) (aq tail) ((index tail).setWidth 16) ∧
    StoreAt r (k+4) (aq tail + 2) (D r k (sp-70) 8) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have ⟨aqLo,aqHi,_,_⟩ := slotBounds tail
  have aq2 : (aq tail + 2).toNat = (aq tail).toNat + 2 :=
    by rw [BitVec.toNat_add,show (2 : Word).toNat = 2 from rfl,Nat.mod_eq_of_lt (by omega)]
  have off70 : (sp-70).toNat = sp.toNat-70 := subNat sp 70 (by omega)
  have s209db3 := op209db3 o h
  have s209db6 := op209db6 o s209db3.dest
  have dx : R r (k+2) 0 = offset tail := by
    rw [s209db6.val,s209db3.val,b.idx,narrow _ (by decide),BitVec.setWidth_eq]; rfl
  have s209db9 := op209db9 o s209db6.dest (a := aq tail)
    (by rw [dx,BitVec.add_comm]; rfl)
    (env.wr s209db6.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have front := (s209db3.trace.trans s209db6.trace).beforeStep s209db9.trace
  have opByte := front.load o (sp-70) 8 (by omega) (by unfold fields; omega)
  have s209dc1 := op209dc1 o s209db9.dest (a := sp-70)
    (by rw [s209db9.regs 7,s209db6.other 7 (by decide),s209db3.other 7 (by decide),b.cmd,BitVec.sub_eq_add_neg,
          BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live s209db9.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) opByte
  have s209dc5 := op209dc5 o s209dc1.dest (a := aq tail + 2)
    (by rw [s209dc1.other 0 (by decide),s209db9.regs 0,dx]; unfold aq
        rw [BitVec.add_comm _ (offset tail),BitVec.add_assoc]; rfl)
    (env.wr s209dc1.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have s209dcb := op209dcb o s209dc5.dest
  have s209dd1 := op209dd1 o s209dcb.dest
  have s209dd6 := op209dd6 o s209dd1.dest
  have trail := (s209dc1.trace.beforeStep s209dc5.trace).afterStep ((s209dcb.trace.trans s209dd1.trace).trans s209dd6.trace)
  refine ⟨s209dd6.dest,⟨⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_,?_,?_⟩
  · rw [s209dd6.regs 4,s209dd1.other 4 (by decide),s209dcb.other 4 (by decide),s209dc5.regs 4,
      s209dc1.other 4 (by decide),s209db9.regs 4,s209db6.other 4 (by decide),s209db3.other 4 (by decide),b.ptr]
  · rw [s209dd6.regs 5,s209dd1.other 5 (by decide),s209dcb.other 5 (by decide),s209dc5.regs 5,
      s209dc1.other 5 (by decide),s209db9.regs 5,s209db6.other 5 (by decide),s209db3.other 5 (by decide),b.bp]
  · rw [s209dd6.regs 7,s209dd1.other 7 (by decide),s209dcb.other 7 (by decide),s209dc5.regs 7,
      s209dc1.other 7 (by decide),s209db9.regs 7,s209db6.other 7 (by decide),s209db3.other 7 (by decide),b.cmd]
  · rw [s209dd6.regs 13,s209dd1.other 13 (by decide),s209dcb.other 13 (by decide),s209dc5.regs 13,
      s209dc1.other 13 (by decide),s209db9.regs 13,s209db6.other 13 (by decide),s209db3.other 13 (by decide),b.idx]
  · rw [s209dd6.regs 3,s209dd1.other 3 (by decide),s209dcb.other 3 (by decide),s209dc5.regs 3,
      s209dc1.other 3 (by decide),s209db9.regs 3,s209db6.other 3 (by decide),s209db3.other 3 (by decide),b.phase]
  · rw [s209dd6.regs 6,s209dd1.other 6 (by decide),s209dcb.other 6 (by decide),s209dc5.regs 6,
      s209dc1.other 6 (by decide),s209db9.regs 6,s209db6.other 6 (by decide),s209db3.other 6 (by decide),b.base]
  · rw [s209dd6.regs 12,s209dd1.other 12 (by decide),s209dcb.other 12 (by decide),s209dc5.regs 12,
      s209dc1.other 12 (by decide),s209db9.regs 12,s209db6.other 12 (by decide),s209db3.other 12 (by decide),b.reply]
  · rw [s209dd6.regs 14,s209dd1.other 14 (by decide),s209dcb.other 14 (by decide),s209dc5.regs 14,
      s209dc1.other 14 (by decide),s209db9.regs 14,s209db6.other 14 (by decide),s209db3.other 14 (by decide),b.polls]
  · rw [s209dd6.regs 15,s209dd1.other 15 (by decide),s209dcb.other 15 (by decide),s209dc5.regs 15,
      s209dc1.other 15 (by decide),s209db9.regs 15,s209db6.other 15 (by decide),s209db3.other 15 (by decide),b.timeout]
  · rw [s209dd6.regs 0,s209dd1.other 0 (by decide),s209dcb.val,s209dc5.regs 0,
      s209dc1.other 0 (by decide),s209db9.regs 0,dx,offset_or]
  · rw [s209dd6.regs 1,s209dd1.val]
  · apply (front.join trail).allow
    intro x hx
    simp [fields,AQ] at hx ⊢
    omega
  · have v : R r (k+2) 13 = index tail := by rw [s209db6.other 13 (by decide),s209db3.other 13 (by decide),b.idx]
    rw [←v]; exact s209db9.issue
  · have v : (R r (k+4) 1).setWidth 8 = D r k (sp-70) 8 := by
      rw [s209dc1.val,narrow _ (by decide),BitVec.setWidth_eq]
    rw [←v]; exact s209dc5.issue

def rawOff (i : Nat) := BitVec.ofNat 64 (4 * (i+1))

def Raw (r : KernelRun) (k : Nat) (sp : Word) (tail : H) (count : Nat) :=
  ∀ i, i < count → StoreAt r (k+5*i+1) (aq tail + rawOff i)
    (D r k (sp-72 + rawOff i) 32)

private theorem rawBound (i : Nat) (h : i < 15) :
    BitVec.ofNat 64 (i+1) <<< 2 = rawOff i ∧ 4 ≤ (rawOff i).toNat ∧ (rawOff i).toNat ≤ 60 := by
  unfold rawOff
  simp only [← BitVec.toNat_inj,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

private theorem copyWords (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209de0)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (b : CopyRegs r k sp tail)
    (si : R r k 1 = 1) (count : Nat) (bd : count ≤ 15) :
    Reached r (k+5*count) root (if count = 15 then 0x209def else 0x209de0) ∧
    CopyRegs r (k+5*count) sp tail ∧ R r (k+5*count) 1 = BitVec.ofNat 64 (count+1) ∧
    Trace r k (k+5*count) AQ ∧ Raw r k sp tail count := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  induction count with
  | zero => exact ⟨h,b,si,.refl,fun _ lt => by omega⟩
  | succ i ih =>
    obtain ⟨pc,z,ix,tr,prev⟩ := ih (by omega)
    rw [ite_eq_right (show i ≠ 15 by omega)] at pc
    have ⟨shift,low,high⟩ := rawBound i bd
    have ⟨aqLo,aqHi,_,_⟩ := slotBounds tail
    have off72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
    have add (a : Word) (ha : a.toNat < 0x1601800) :
        (a + rawOff i).toNat = a.toNat + (rawOff i).toNat := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    have src := add (sp-72) (by omega)
    have dst := add (aq tail) (by omega)
    have rd := tr.load o (sp-72 + rawOff i) 32 (by omega) (by simp [fields,AQ]; omega)
    have a := op209de0 o pc (a := sp-72 + rawOff i) (by rw [z.cmd,ix,shift]; exact BitVec.add_zero _)
      (env.live pc (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rd
    have w := op209de3 o a.dest (a := aq tail + rawOff i)
      (by rw [a.other 0 (by decide),z.dst,a.other 1 (by decide),ix,shift]; exact BitVec.add_zero _)
      (env.wr a.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
    have c := op209de6 o w.dest
    obtain ⟨d,fd⟩ := op209de9 o c.dest
    have nxt : R r (k+5*i+3) 1 = BitVec.ofNat 64 (i+1+1) := by
      rw [c.val,w.regs 1,a.other 1 (by decide),ix,BitVec.ofNat_add (x := i+1)]; rfl
    have flag : cc (stage r (k+5*i+4)) 5 = decide (i+1 ≠ 15) := by
      rw [cc,fd,cmpNE,nxt,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
      rw [Ne,←BitVec.toNat_inj,BitVec.toNat_ofNat,show (16 : Word).toNat = 16 from rfl]
      omega
    have e := op209ded o d.dest _ flag
    have other (j : BitVec 5) (j1 : j ≠ 1) (j2 : j ≠ 2) : R r (k+5*i+5) j = R r (k+5*i) j := by
      rw [e.regs j,d.regs j,c.other j j1,w.regs j,a.other j j2]
    rw [show k+5*(i+1) = k+5*i+5 by omega]
    refine ⟨?_,⟨⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_,?_⟩
    · have dest := e.dest
      by_cases last : i+1 = 15 <;> simp [last] at dest ⊢ <;> exact dest
    · exact (other _ (by decide) (by decide)).trans z.ptr
    · exact (other _ (by decide) (by decide)).trans z.bp
    · exact (other _ (by decide) (by decide)).trans z.cmd
    · exact (other _ (by decide) (by decide)).trans z.idx
    · exact (other _ (by decide) (by decide)).trans z.phase
    · exact (other _ (by decide) (by decide)).trans z.base
    · exact (other _ (by decide) (by decide)).trans z.reply
    · exact (other _ (by decide) (by decide)).trans z.polls
    · exact (other _ (by decide) (by decide)).trans z.timeout
    · exact (other _ (by decide) (by decide)).trans z.dst
    · rw [e.regs 1,d.regs 1,nxt]
    · refine tr.trans ?_
      apply ((((a.trace.beforeStep w.trace).afterStep c.trace).afterStep d.trace).afterStep e.trace).allow
      intro x hx
      unfold fields at hx
      simp [AQ,fields]
      omega
    · intro j hj
      by_cases same : j = i
      · subst j
        have v : (R r (k+5*i+1) 2).setWidth 32 = D r k (sp-72 + rawOff i) 32 := by
          rw [a.val,narrow _ (by decide),BitVec.setWidth_eq]
        rw [←v]
        exact w.issue
      · exact prev j (by omega)

private structure Posted (r : KernelRun) (k : Nat) (sp : Word) (tail : H) : Prop extends Local r k sp where
  idx : R r k 13 = index tail
  phase : R r k 3 = owner tail
  reply : R r k 12 = sp-136
  polls : R r k 14 = 1000000
  timeout : R r k 15 = 10000000
  next : D r k aqTail 16 = tail+1

private theorem publish (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209def)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (b : CopyRegs r k sp tail)
    (prev : D r k aqTail 16 = tail) :
    Reached r (k+10) root 0x209e16 ∧ Posted r (k+10) sp tail ∧
    Trace r k (k+10) AdminIO ∧
    StoreAt r (k+3) (aq tail + 3) (D r k (sp-69) 8) ∧
    StoreAt r (k+6) aqTail (tail+1) ∧ StoreAt r (k+9) 0xa800002c ((tail+1).setWidth 32) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have ⟨aqLo,aqHi,_,_⟩ := slotBounds tail
  have aq3 : (aq tail + 3).toNat = (aq tail).toNat + 3 := by
    rw [BitVec.toNat_add,show (3 : Word).toNat = 3 from rfl,Nat.mod_eq_of_lt (by omega)]
  have off69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  have s209def := op209def o h (a := sp-69)
    (by rw [b.cmd,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live h (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  have s209df3 := op209df3 o s209def.dest
  have s209df6 := op209df6 o s209df3.dest
  have cx : R r (k+3) 1 = offset tail := by
    rw [s209df6.val,s209df3.val,s209def.other 13 (by decide),b.idx,narrow _ (by decide),BitVec.setWidth_eq]; rfl
  have base : R r (k+3) 6 = 0x1601000 := ((s209df6.other 6 (by decide)).trans ((s209df3.other 6 (by decide)).trans ((s209def.other 6 (by decide)).trans (b.base))))
  have s209df9 := op209df9 o s209df6.dest (a := aq tail + 3) (by rw [base,cx,BitVec.shiftLeft_zero]; rfl)
    (env.wr s209df6.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have s209dfd := op209dfd o s209df9.dest rfl
    (env.live s209df9.dest (by unfold AdminPC; decide) _ _ (by unfold Region; decide)) rfl
  have s209e03 := op209e03 o s209dfd.dest
  have s209e05 := op209e05 o s209e03.dest rfl
    (env.wr s209e03.dest (by unfold AdminPC; decide) _ _ (by unfold Region; decide))
  have s209e0c := op209e0c o s209e05.dest
  have s209e0f := op209e0f o s209e0c.dest
  have s209e14 := op209e14 o s209e0f.dest (a := 0xa800002c)
    (by rw [s209e0f.val]; rfl) (by unfold Bar; decide) (env.doorbell s209e0f.dest)
  have beforeTail := ((s209def.trace.trans s209df3.trace).trans s209df6.trace).beforeStep s209df9.trace
  have tailVal := (beforeTail.load o aqTail 16 (by decide) (by simp [fields,aqTail]; omega)).trans prev
  have inc : (R r (k+6) 0).setWidth 16 = tail+1 := by
    rw [s209e03.val,s209dfd.val,stepTail,tailVal]
  have db : (R r (k+9) 0).setWidth 32 = (tail+1).setWidth 32 := by
    rw [s209e0f.other 0 (by decide),s209e0c.val,s209e05.regs 0,inc,narrow _ (by decide)]
  have afterTail := (s209e0c.trace.trans s209e0f.trace).beforeStep s209e14.trace
  have ring := ((s209dfd.trace.trans s209e03.trace).beforeStep s209e05.trace).join afterTail
  have tr := beforeTail.join ring
  refine ⟨s209e14.dest,⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [s209e14.regs 4,s209e0f.other 4 (by decide),s209e0c.other 4 (by decide),s209e05.regs 4,
      s209e03.other 4 (by decide),s209dfd.other 4 (by decide),s209df9.regs 4,s209df6.other 4 (by decide),
      s209df3.other 4 (by decide),s209def.other 4 (by decide),b.ptr]
  · rw [s209e14.regs 5,s209e0f.other 5 (by decide),s209e0c.other 5 (by decide),s209e05.regs 5,
      s209e03.other 5 (by decide),s209dfd.other 5 (by decide),s209df9.regs 5,s209df6.other 5 (by decide),
      s209df3.other 5 (by decide),s209def.other 5 (by decide),b.bp]
  · rw [s209e14.regs 13,s209e0f.other 13 (by decide),s209e0c.other 13 (by decide),s209e05.regs 13,
      s209e03.other 13 (by decide),s209dfd.other 13 (by decide),s209df9.regs 13,s209df6.other 13 (by decide),
      s209df3.other 13 (by decide),s209def.other 13 (by decide),b.idx]
  · rw [s209e14.regs 3,s209e0f.other 3 (by decide),s209e0c.other 3 (by decide),s209e05.regs 3,
      s209e03.other 3 (by decide),s209dfd.other 3 (by decide),s209df9.regs 3,s209df6.other 3 (by decide),
      s209df3.other 3 (by decide),s209def.other 3 (by decide),b.phase]
  · rw [s209e14.regs 12,s209e0f.other 12 (by decide),s209e0c.other 12 (by decide),s209e05.regs 12,
      s209e03.other 12 (by decide),s209dfd.other 12 (by decide),s209df9.regs 12,s209df6.other 12 (by decide),
      s209df3.other 12 (by decide),s209def.other 12 (by decide),b.reply]
  · rw [s209e14.regs 14,s209e0f.other 14 (by decide),s209e0c.other 14 (by decide),s209e05.regs 14,
      s209e03.other 14 (by decide),s209dfd.other 14 (by decide),s209df9.regs 14,s209df6.other 14 (by decide),
      s209df3.other 14 (by decide),s209def.other 14 (by decide),b.polls]
  · rw [s209e14.regs 15,s209e0f.other 15 (by decide),s209e0c.other 15 (by decide),s209e05.regs 15,
      s209e03.other 15 (by decide),s209dfd.other 15 (by decide),s209df9.regs 15,s209df6.other 15 (by decide),
      s209df3.other 15 (by decide),s209def.other 15 (by decide),b.timeout]
  · exact (afterTail.load o aqTail 16 (by decide) (by simp [fields,aqTail]; omega)).trans
      ((s209e05.load (by decide) (by decide) (by decide)).trans inc)
  · apply tr.allow
    intro x hx
    simp [AdminIO,fields] at hx ⊢
    omega
  · have val : (R r (k+3) 0).setWidth 8 = D r k (sp-69) 8 := by
      rw [s209df6.other 0 (by decide),s209df3.other 0 (by decide),s209def.val,narrow _ (by decide),BitVec.setWidth_eq]
    rw [←val]; exact s209df9.issue
  · rw [←inc]; exact s209e05.issue
  · rw [←db]; exact s209e14.issue

structure Submission (r : KernelRun) (k : Nat) (sp : Word) (tail : H) : Prop where
  initial : D r k aqTail 16 = tail
  stamp : StoreAt r (k+18) (sp-72) ((index tail).setWidth 16)
  update : StoreAt r (k+22) (sp-69) (flagByte tail (D r k (sp-69) 8))
  command : StoreAt r (k+25) (aq tail) ((index tail).setWidth 16)
  opcode : StoreAt r (k+27) (aq tail + 2) (D r k (sp-70) 8)
  payload : ∀ i, i < 15 → StoreAt r (k+31+5*i+1) (aq tail + rawOff i) (D r k (sp-72 + rawOff i) 32)
  publish : StoreAt r (k+109) (aq tail + 3) (flagByte tail (D r k (sp-69) 8))
  advance : StoreAt r (k+112) aqTail (tail+1)
  ring : StoreAt r (k+115) 0xa800002c ((tail+1).setWidth 32)

private theorem submit (o : Ordinary r) (env : Env r root) (c : AdminCall r k root sp sq)
    (ht : D r k aqTail 16 = tail) :
    Reached r (k+116) root 0x209e16 ∧ Posted r (k+116) sp tail ∧
    Submission r k sp tail ∧
    Trace r k (k+8) (StackPart (sp-144)) ∧ SavedFrame r k (k+8) sp ∧
    Trace r (k+8) (k+116) (Work sp) := by
  have stackMin := stackFloor_min
  have lo := c.lo
  have hi := c.hi
  have off69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  have off70 : (sp-70).toNat = sp.toNat-70 := subNat sp 70 (by omega)
  have off72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
  have off144 : (sp-144).toNat = sp.toNat-144 := subNat sp 144 (by omega)
  obtain ⟨a,ta,saved,loc,di,si,timeout,polls⟩ := enter o env c
  have taTail := (scratchLoad o ta (a := aqTail) (n := 16) (by decide)).trans ht
  obtain ⟨b,sb,tb,flagsVal,stamp,upd⟩ := header o env a lo hi loc di si timeout polls taTail
  obtain ⟨d,sd,ix,td,cmd,opcode⟩ := beginCopy o env b lo hi sb
  obtain ⟨e,se,_,te,raw⟩ := copyWords o env d lo hi sd ix 15 (by decide)
  have pre := ((ta.join tb).join td).join te
  have prev := (pre.load o aqTail 16 (by decide) (by simp [fields,AQ,StackPart,aqTail]; omega)).trans ht
  obtain ⟨f,sf,tf,ownerSet,inc,db⟩ := publish o env e lo hi se prev
  have orig := ta.load o (sp-69) 8 (by omega) (by unfold fields StackPart; omega)
  have origOp := (ta.join tb).load o (sp-70) 8 (by omega) (by unfold fields StackPart; omega)
  have finalFlags := ((td.join te).load o (sp-69) 8 (by omega) (by simp [fields,AQ]; omega)).trans flagsVal
  rw [orig] at upd finalFlags
  rw [origOp] at opcode
  rw [finalFlags] at ownerSet
  refine ⟨f,sf,⟨ht,stamp,upd,cmd,opcode,?_,ownerSet,inc,db⟩,ta,saved,?_⟩
  · intro i bi
    have ⟨_,low,high⟩ := rawBound i bi
    have add : (sp-72 + rawOff i).toNat = (sp-72).toNat + (rawOff i).toNat := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    have source := ((ta.join tb).join td).load o (sp-72 + rawOff i) 32 (by omega)
      (by simp [fields,AQ,StackPart]; omega)
    rw [←source]
    exact raw i bi
  · apply (((tb.join td).join te).join tf).allow
    intro x hx
    simp [Work,StackPart,fields,AdminIO,AQ] at hx ⊢
    omega

private theorem clockCall (o : Ordinary r) (env : Env r root) (h : Reached r k root p)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (ps : R r k 4 = sp-216)
    (call : Ordinary r → Reached r k root p → R r k 4 - 8 = sp-224 → Cell (M r k) (sp-224) →
      Pushed r k root 0x206d60 (sp-224) ret ∧ Trace r k (k+1) (octets (sp-224)))
    (pc : AdminPC p) (low : ret.toNat < 2^32) :
    AbiReturn r k (k+19) root (sp-224) ret (clockValue r (k+1)) (StackPart (sp-216)) := by
  have stackMin := stackFloor_min
  have off : (sp-224).toNat = sp.toNat-224 := subNat sp 224 (by omega)
  have off' : (sp-216).toNat = sp.toNat-216 := subNat sp 216 (by omega)
  obtain ⟨a,ta⟩ := call o h (by rw [ps,BitVec.sub_sub]; rfl) (env.cell h pc _ (by omega) (by omega))
  have z := clock_now_ns o env a.dest (pushPtr a) a.top (by omega) (by omega) low
  refine ⟨⟨z.dest,?_,z.stack,z.val⟩,⟨z.saved.bx.trans (pushRegs a _ (by decide)),
    z.saved.bp.trans (pushRegs a _ (by decide)),z.saved.r12.trans (pushRegs a _ (by decide)),
    z.saved.r13.trans (pushRegs a _ (by decide)),z.saved.r14.trans (pushRegs a _ (by decide)),
    z.saved.r15.trans (pushRegs a _ (by decide))⟩⟩
  apply (ta.join z.trace).allow
  unfold octets StackPart
  omega

private theorem afterClock : sp-224+8 = sp-216 := by
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl

def Elapsed (r : KernelRun) (k : Nat) (start : Word) :=
  (clockValue r (k+1) - start).toNat

private theorem counterFacts (fuel : Nat) (bd : fuel < 0xffffffff) :
    ((BitVec.ofNat 64 fuel).setWidth 32).toNat = fuel ∧
    (fuel ≠ 0 → ((BitVec.ofNat 64 fuel).setWidth 32 - 1).setWidth 64 = BitVec.ofNat 64 (fuel-1)) := by
  simp only [←BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_ofNat,show (1 : B).toNat = 1 from rfl]
  omega

private structure PollRegs (r : KernelRun) (k : Nat) (sp : Word) (tail : H) (start : Word)
    (fuel : Nat) : Prop extends Local r k sp where
  phase : R r k 3 = owner tail
  status : R r k 12 = acq tail + 3
  time : R r k 13 = start
  count : R r k 14 = BitVec.ofNat 64 fuel
  timeout : R r k 15 = 10000000

private theorem replyAddr (tail : H) (n : Word) :
    0x1601000 + offset tail + (0x1000 + n) = acq tail + n := by
  rw [←BitVec.add_assoc,BitVec.add_assoc 0x1601000,BitVec.add_comm (offset tail),
      ←BitVec.add_assoc]
  rfl

private theorem beginPoll (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209e16)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (b : Posted r k sp tail) :
    Reached r (k+33) root 0x209e50 ∧ Trace r k (k+33) (StackPart (sp-192)) ∧
    PollRegs r (k+33) sp tail (clockValue r (k+1)) 999999 ∧
    D r (k+33) (sp-200) 64 = index tail ∧ D r (k+33) (sp-208) 64 = sp-136 := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have off192 : (sp-192).toNat = sp.toNat-192 := subNat sp 192 (by omega)
  have off200 : (sp-200).toNat = sp.toNat-200 := subNat sp 200 (by omega)
  have off208 : (sp-208).toNat = sp.toNat-208 := subNat sp 208 (by omega)
  have off216 : (sp-216).toNat = sp.toNat-216 := subNat sp 216 (by omega)
  have z := clockCall o env h lo hi b.ptr (ret := 0x209e1b) op209e16
    (by unfold AdminPC; decide) (by decide)
  have s209e1b := op209e1b o z.dest
  have s209e20 := op209e20 o s209e1b.dest
  have s209e23 := op209e23 o s209e20.dest
  have s209e26 := op209e26 o s209e23.dest
  obtain ⟨s209e28,g209e28⟩ := op209e28 o s209e26.dest
  have flag : cc (stage r (k+24)) 4 = false := by
    rw [g209e28,s209e26.other 14 (by decide),s209e23.other 14 (by decide),s209e20.other 14 (by decide),
      s209e1b.other 14 (by decide),z.saved.r14,b.polls]
    rfl
  have s209e2b := op209e2b o s209e28.dest false flag
  have bp : R r (k+25) 5 = sp-152 := by
    rw [s209e2b.regs 5,s209e28.regs 5,s209e26.other 5 (by decide),s209e23.other 5 (by decide),
      s209e20.other 5 (by decide),s209e1b.other 5 (by decide),z.saved.bp,b.bp]
  have reply : R r (k+25) 12 = sp-136 := by
    rw [s209e2b.regs 12,s209e28.regs 12,s209e26.other 12 (by decide),s209e23.other 12 (by decide),
      s209e20.other 12 (by decide),s209e1b.other 12 (by decide),z.saved.r12,b.reply]
  have s209e31 := op209e31 o s209e2b.dest (a := sp-208)
    (by rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr s209e2b.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have idx : R r (k+26) 2 = index tail := by
    rw [s209e31.regs 2,s209e2b.regs 2,s209e28.regs 2,s209e26.other 2 (by decide),s209e23.other 2 (by decide),
      s209e20.val,s209e1b.other 13 (by decide),z.saved.r13,b.idx]
  have s209e35 := op209e35 o s209e31.dest (a := sp-200)
    (by rw [s209e31.regs 5,bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr s209e31.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have s209e39 := op209e39 o s209e35.dest
  have s209e3b := op209e3b o s209e39.dest
  have s209e3e := op209e3e o s209e3b.dest
  have s209e42 := op209e42 o s209e3e.dest
  have s209e49 := op209e49 o s209e42.dest
  have s209e4c := op209e4c o s209e49.dest
  have ax : R r (k+29) 0 = offset tail := by
    rw [s209e3b.val,s209e39.val,s209e35.regs 2,idx,narrow _ (by decide),BitVec.setWidth_eq]
    rfl
  have status : R r (k+31) 12 = acq tail + 3 := by
    rw [s209e42.val,s209e3e.val,s209e3b.other 1 (by decide),s209e39.other 1 (by decide),s209e35.regs 1,s209e31.regs 1,
      s209e2b.regs 1,s209e28.regs 1,s209e26.other 1 (by decide),s209e23.other 1 (by decide),s209e20.other 1 (by decide),
      s209e1b.val,ax,
      BitVec.shiftLeft_zero,show (0x1601000 : Word) + offset tail + (0 : Word) = 0x1601000 + offset tail from BitVec.add_zero _]
    exact replyAddr tail 3
  have tr := z.trace.afterStep (((((s209e1b.trace.trans s209e20.trace).trans s209e23.trace).trans s209e26.trace).trans s209e28.trace).trans s209e2b.trace)
  have last := (((((s209e39.trace.trans s209e3b.trace).trans s209e3e.trace).trans s209e42.trace).trans s209e49.trace).trans s209e4c.trace)
  refine ⟨s209e4c.dest,?_,⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · apply (((tr.join s209e31.trace).join s209e35.trace).afterStep last).allow
    unfold fields StackPart
    omega
  · rw [s209e4c.regs 4,s209e49.other 4 (by decide),s209e42.other 4 (by decide),s209e3e.other 4 (by decide),
      s209e3b.other 4 (by decide),s209e39.other 4 (by decide),s209e35.regs 4,s209e31.regs 4,s209e2b.regs 4,
      s209e28.regs 4,s209e26.other 4 (by decide),s209e23.other 4 (by decide),s209e20.other 4 (by decide),
      s209e1b.other 4 (by decide),z.stack,afterClock]
  · rw [s209e4c.regs 5,s209e49.other 5 (by decide),s209e42.other 5 (by decide),s209e3e.other 5 (by decide),
      s209e3b.other 5 (by decide),s209e39.other 5 (by decide),s209e35.regs 5,s209e31.regs 5,bp]
  · rw [s209e4c.regs 3,s209e49.other 3 (by decide),s209e42.other 3 (by decide),s209e3e.other 3 (by decide),
      s209e3b.other 3 (by decide),s209e39.other 3 (by decide),s209e35.regs 3,s209e31.regs 3,s209e2b.regs 3,
      s209e28.regs 3,s209e26.other 3 (by decide),s209e23.other 3 (by decide),s209e20.other 3 (by decide),
      s209e1b.other 3 (by decide),z.saved.bx,b.phase]
  · rw [s209e4c.regs 12,s209e49.other 12 (by decide),status]
  · rw [s209e4c.regs 13,s209e49.other 13 (by decide),s209e42.other 13 (by decide),s209e3e.other 13 (by decide),
      s209e3b.other 13 (by decide),s209e39.other 13 (by decide),s209e35.regs 13,s209e31.regs 13,s209e2b.regs 13,
      s209e28.regs 13,s209e26.other 13 (by decide),s209e23.val,s209e20.other 0 (by decide),s209e1b.other 0 (by decide),
      z.val]
  · rw [s209e4c.regs 14,s209e49.val,s209e42.other 14 (by decide),s209e3e.other 14 (by decide),
      s209e3b.other 14 (by decide),s209e39.other 14 (by decide),s209e35.regs 14,s209e31.regs 14,s209e2b.regs 14,
      s209e28.regs 14,s209e26.other 14 (by decide),s209e23.other 14 (by decide),s209e20.other 14 (by decide),
      s209e1b.other 14 (by decide),z.saved.r14,b.polls]; rfl
  · rw [s209e4c.regs 15,s209e49.other 15 (by decide),s209e42.other 15 (by decide),s209e3e.other 15 (by decide),
      s209e3b.other 15 (by decide),s209e39.other 15 (by decide),s209e35.regs 15,s209e31.regs 15,s209e2b.regs 15,
      s209e28.regs 15,s209e26.other 15 (by decide),s209e23.other 15 (by decide),s209e20.other 15 (by decide),
      s209e1b.other 15 (by decide),z.saved.r15,b.timeout]
  · exact (noLoad last o _ _ (by omega)).trans
      ((s209e35.load (by omega) (by decide) (by decide)).trans idx)
  · exact ((s209e35.trace.afterStep last).load o _ _ (by omega) (by unfold fields; omega)).trans
      ((s209e31.load (by omega) (by decide) (by decide)).trans reply)

def Match (r : KernelRun) (k : Nat) (tail : H) :=
  (owner tail).setWidth 32 = (D r k (acq tail + 3) 8).setWidth 32 &&& 1

instance (r : KernelRun) (k : Nat) (tail : H) : Decidable (Match r k tail) := by
  unfold Match
  infer_instance

private theorem checkPhase (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209e50)
    (b : PollRegs r k sp tail start fuel) :
    Reached r (k+4) root (if Match r k tail then 0x209e7d else 0x209e5c) ∧
    Trace r k (k+4) noneAt ∧ PollRegs r (k+4) sp tail start fuel := by
  have stackMax := stackFloor_max
  have ⟨_,_,cl,ch⟩ := slotBounds tail
  have eq : (acq tail + 3).toNat = (acq tail).toNat + 3 := by
    rw [BitVec.toNat_add,show (3 : Word).toNat = 3 from rfl,Nat.mod_eq_of_lt (by omega)]
  have a152 := op209e50 o h (a := acq tail + 3)
    (by rw [b.status]; exact BitVec.add_zero _)
    (env.live h (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  have a153 := op209e55 o a152.dest
  obtain ⟨a154,f154⟩ := op209e58 o a153.dest
  have flag : cc (stage r (k+3)) 4 = decide (Match r k tail) := by
    rw [cc,f154,cmpE,a153.other 3 (by decide),a152.other 3 (by decide),b.phase,a153.val,
      a152.val,narrow _ (by decide),BitVec.setWidth_eq,narrow _ (by decide)]
    rfl
  have a155 := op209e5a o a154.dest _ flag
  have dest := a155.dest
  simp only [decide_eq_true_eq] at dest
  refine ⟨dest,(((a152.trace.trans a153.trace).trans a154.trace).trans a155.trace),⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · rw [a155.regs 4,a154.regs 4,a153.other 4 (by decide),a152.other 4 (by decide),b.ptr]
  · rw [a155.regs 5,a154.regs 5,a153.other 5 (by decide),a152.other 5 (by decide),b.bp]
  · rw [a155.regs 3,a154.regs 3,a153.other 3 (by decide),a152.other 3 (by decide),b.phase]
  · rw [a155.regs 12,a154.regs 12,a153.other 12 (by decide),a152.other 12 (by decide),b.status]
  · rw [a155.regs 13,a154.regs 13,a153.other 13 (by decide),a152.other 13 (by decide),b.time]
  · rw [a155.regs 14,a154.regs 14,a153.other 14 (by decide),a152.other 14 (by decide),b.count]
  · rw [a155.regs 15,a154.regs 15,a153.other 15 (by decide),a152.other 15 (by decide),b.timeout]

private structure Exit (r : KernelRun) (k : Nat) (root sp : Word) (ok : Bool) : Prop where
  pc : Reached r k root 0x209f18
  ptr : R r k 4 = sp-216
  ans : R r k 0 = boolWord ok

def Expired (r : KernelRun) (k : Nat) (start : Word) :=
  10000000 ≤ Elapsed r k start

private theorem delay (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209e5c)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000)
    (b : PollRegs r k sp tail start fuel) (bd : fuel < 0xffffffff) :
    ((Expired r k start ∨ fuel = 0) ∧
      ∃ j, Trace r k j (StackPart (sp-216)) ∧ Exit r j root sp false) ∨
    (¬Expired r k start ∧ fuel ≠ 0 ∧ Reached r (k+26) root 0x209e50 ∧
      Trace r k (k+26) (StackPart (sp-216)) ∧ PollRegs r (k+26) sp tail start (fuel-1)) := by
  have stackMin := stackFloor_min
  have z := clockCall o env h lo hi b.ptr (ret := 0x209e61) op209e5c
    (by unfold AdminPC; decide) (by decide)
  have a := op209e61 o z.dest
  obtain ⟨d,fd⟩ := op209e64 o a.dest
  have c := op209e68 o d.dest
  obtain ⟨g,fg⟩ := op209e6b o c.dest
  have tr := z.trace.afterStep (((a.trace.trans d.trace).trans c.trace).trans g.trace)
  have cmp : cc (stage r (k+23)) 3 = decide (10000000 ≤ Elapsed r k start) := by
    rw [cc,fg,cmpAE,c.other 0 (by decide),d.other 0 (by decide),a.val,z.val,z.saved.r13,b.time,
      c.other 15 (by decide),d.other 15 (by decide),a.other 15 (by decide),z.saved.r15,b.timeout]
    rfl
  have same (j : BitVec 5) (j0 : j ≠ 0) (j1 : j ≠ 1) (j14 : j ≠ 14) :
      R r (k+23) j = R r (k+19) j := by
    rw [g.regs j,c.other j j1,d.other j j14,a.other j j0]
  have ptr := (same 4 (by decide) (by decide) (by decide)).trans (z.stack.trans afterClock)
  by_cases t : Expired r k start
  · have j := op209e6e o g.dest true (cmp.trans (decide_eq_true t))
    have p := op209f16 o j.dest
    exact .inl ⟨.inl t,_,(tr.afterStep j.trace).afterStep p.trace,p.dest,
      (p.other 4 (by decide)).trans ((j.regs _).trans ptr),p.val⟩
  have j := op209e6e o g.dest false (cmp.trans (decide_eq_false t))
  obtain ⟨m,fm⟩ := op209e74 o j.dest
  have carry : cc (stage r (k+25)) 4 = decide (fuel ≠ 0) := by
    rw [fm,BitVec.and_self,j.regs 1,g.regs 1,c.val,mergeByte,fd,
      a.other 14 (by decide),z.saved.r14,b.count,(counterFacts fuel bd).1]
    by_cases lt : fuel < 1
    · rw [decide_eq_true lt,decide_eq_false (show ¬fuel ≠ 0 by omega)]; rfl
    · rw [decide_eq_false lt,decide_eq_true (show fuel ≠ 0 by omega)]; rfl
  have tr' := (tr.afterStep j.trace).afterStep m.trace
  by_cases zero : fuel = 0
  · have n := op209e76 o m.dest false (carry.trans (decide_eq_false (by simp [zero])))
    have p := op209e78 o n.dest
    have q := op209f16 o p.dest
    refine .inl ⟨.inr zero,_,((tr'.afterStep n.trace).afterStep p.trace).afterStep q.trace,q.dest,?_,q.val⟩
    rw [q.other 4 (by decide),p.regs 4,n.regs 4,m.regs 4,j.regs 4,ptr]
  have n := op209e76 o m.dest true (carry.trans (decide_eq_true zero))
  have keep (x) : R r (k+26) x = R r (k+23) x := by rw [n.regs x,m.regs x,j.regs x]
  refine .inr ⟨t,zero,n.dest,tr'.afterStep n.trace,⟨⟨(keep _).trans ptr,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · rw [keep,same 5 (by decide) (by decide) (by decide),z.saved.bp,b.bp]
  · rw [keep,same 3 (by decide) (by decide) (by decide),z.saved.bx,b.phase]
  · rw [keep,same 12 (by decide) (by decide) (by decide),z.saved.r12,b.status]
  · rw [keep,same 13 (by decide) (by decide) (by decide),z.saved.r13,b.time]
  · rw [keep,g.regs 14,c.other 14 (by decide),d.val,a.other 14 (by decide),z.saved.r14,b.count]
    exact (counterFacts fuel bd).2 zero
  · rw [keep,same 15 (by decide) (by decide) (by decide),z.saved.r15,b.timeout]

structure Copied (r : KernelRun) (k l : Nat) (sp : Word) (tail : H) : Prop where
  word0 : D r l (sp-136) 64 = D r (k+4) (acq tail + 0) 64
  word1 : D r l (sp-128) 64 = D r (k+5) (acq tail + 8) 64
  word2 : D r l (sp-120) 64 = D r (k+18) (acq tail + 16) 64
  word3 : D r l (sp-112) 64 = D r (k+16) (acq tail + 24) 64
  word4 : D r l (sp-104) 64 = D r (k+14) (acq tail + 32) 64
  word5 : D r l (sp-96) 64 = D r (k+12) (acq tail + 40) 64
  word6 : D r l (sp-88) 64 = D r (k+10) (acq tail + 48) 64
  word7 : D r l (sp-80) 64 = D r (k+8) (acq tail + 56) 64

private structure CheckRegs (r : KernelRun) (k : Nat) (sp : Word) (tail : H) : Prop extends Local r k sp where
  idx : R r k 8 = index tail
  phase : R r k 3 = owner tail
  reply : R r k 6 = sp-136

private theorem copyReply (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209e7d)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000)
    (b : PollRegs r k sp tail start fuel)
    (idx : D r k (sp-200) 64 = index tail) (reply : D r k (sp-208) 64 = sp-136) :
    Reached r (k+21) root 0x209eef ∧ Trace r k (k+21) (fields (sp-136) 64) ∧
    Copied r k (k+21) sp tail ∧ CheckRegs r (k+21) sp tail := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have ⟨_,_,cl,ch⟩ := slotBounds tail
  have off80 : (sp-80).toNat = sp.toNat-80 := subNat sp 80 (by omega)
  have off88 : (sp-88).toNat = sp.toNat-88 := subNat sp 88 (by omega)
  have off96 : (sp-96).toNat = sp.toNat-96 := subNat sp 96 (by omega)
  have off104 : (sp-104).toNat = sp.toNat-104 := subNat sp 104 (by omega)
  have off112 : (sp-112).toNat = sp.toNat-112 := subNat sp 112 (by omega)
  have off120 : (sp-120).toNat = sp.toNat-120 := subNat sp 120 (by omega)
  have off128 : (sp-128).toNat = sp.toNat-128 := subNat sp 128 (by omega)
  have off136 : (sp-136).toNat = sp.toNat-136 := subNat sp 136 (by omega)
  have off200 : (sp-200).toNat = sp.toNat-200 := subNat sp 200 (by omega)
  have off208 : (sp-208).toNat = sp.toNat-208 := subNat sp 208 (by omega)
  have bound (n : Nat) (hn : n ≤ 56) :
      stackFloor ≤ (acq tail + BitVec.ofNat 64 n).toNat ∧
      (acq tail + BitVec.ofNat 64 n).toNat+8 ≤ 0x1630000 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have a185 := op209e7d o h (a := sp-200)
    (by rw [b.bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live h (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) idx
  have a186 := op209e81 o a185.dest
  have a187 := op209e84 o a186.dest
  have ax : R r (k+3) 0 = offset tail := by
    rw [a187.val,a186.val,a185.val,narrow _ (by decide),BitVec.setWidth_eq]; rfl
  have base := op209e87 o a187.dest
  have cq : R r (k+4) 7 + (R r (k+4) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [base.val,base.other 0 (by decide),ax,BitVec.shiftLeft_zero]
  have a188 := op209e8c o base.dest (a := acq tail + 0) (by rw [cq]; exact replyAddr tail 0)
    (env.live base.dest (by unfold AdminPC; decide) _ _ (.inl (bound 0 (by decide)))) rfl
  have cq189 : R r (k+5) 7 + (R r (k+5) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a188.other 7 (by decide),a188.other 0 (by decide),cq]
  have a189 := op209e94 o a188.dest (a := acq tail + 8) (by rw [cq189]; exact replyAddr tail 8)
    (env.live a188.dest (by unfold AdminPC; decide) _ _ (.inl (bound 8 (by decide)))) rfl
  have front := (((((a185.trace.trans a186.trace).trans a187.trace).trans base.trace).trans a188.trace).trans a189.trace)
  have saved := (front.load o (sp-208) 64 (by omega) (by intro _ _; exact fun h => h)).trans reply
  have bp : R r (k+6) 5 = sp-152 := by
    rw [a189.other 5 (by decide),a188.other 5 (by decide),base.other 5 (by decide),a187.other 5 (by decide),
      a186.other 5 (by decide),
      a185.other 5 (by decide),b.bp]
  have a190 := op209e9c o a189.dest (a := sp-208)
    (by rw [bp,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live a189.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) saved
  have a191 := op209ea0 o a190.dest (a := sp-136)
    (by rw [a190.val]; exact BitVec.add_zero _)
    (env.wr a190.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have cq192 : R r (k+8) 7 + (R r (k+8) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a191.regs 7,a190.other 7 (by decide),a189.other 7 (by decide),a191.regs 0,a190.other 0 (by decide),
      a189.other 0 (by decide),cq189]
  have a192 := op209ea3 o a191.dest (a := acq tail + 56) (by rw [cq192]; exact replyAddr tail 56)
    (env.live a191.dest (by unfold AdminPC; decide) _ _ (.inl (bound 56 (by decide)))) rfl
  have di193 : R r (k+9) 6 = sp-136 := by
    rw [a192.other 6 (by decide),a191.regs 6,a190.val]
  have a193 := op209eab o a192.dest (a := sp-80)
    (by rw [di193,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a192.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have cq194 : R r (k+10) 7 + (R r (k+10) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a193.regs 7,a192.other 7 (by decide),a193.regs 0,a192.other 0 (by decide),cq192]
  have a194 := op209eaf o a193.dest (a := acq tail + 48) (by rw [cq194]; exact replyAddr tail 48)
    (env.live a193.dest (by unfold AdminPC; decide) _ _ (.inl (bound 48 (by decide)))) rfl
  have di195 : R r (k+11) 6 = sp-136 := by
    rw [a194.other 6 (by decide),a193.regs 6,di193]
  have a195 := op209eb7 o a194.dest (a := sp-88)
    (by rw [di195,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a194.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have cq196 : R r (k+12) 7 + (R r (k+12) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a195.regs 7,a194.other 7 (by decide),a195.regs 0,a194.other 0 (by decide),cq194]
  have a196 := op209ebb o a195.dest (a := acq tail + 40) (by rw [cq196]; exact replyAddr tail 40)
    (env.live a195.dest (by unfold AdminPC; decide) _ _ (.inl (bound 40 (by decide)))) rfl
  have di197 : R r (k+13) 6 = sp-136 := by
    rw [a196.other 6 (by decide),a195.regs 6,di195]
  have a197 := op209ec3 o a196.dest (a := sp-96)
    (by rw [di197,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a196.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have cq198 : R r (k+14) 7 + (R r (k+14) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a197.regs 7,a196.other 7 (by decide),a197.regs 0,a196.other 0 (by decide),cq196]
  have a198 := op209ec7 o a197.dest (a := acq tail + 32) (by rw [cq198]; exact replyAddr tail 32)
    (env.live a197.dest (by unfold AdminPC; decide) _ _ (.inl (bound 32 (by decide)))) rfl
  have di199 : R r (k+15) 6 = sp-136 := by
    rw [a198.other 6 (by decide),a197.regs 6,di197]
  have a199 := op209ecf o a198.dest (a := sp-104)
    (by rw [di199,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a198.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have cq200 : R r (k+16) 7 + (R r (k+16) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a199.regs 7,a198.other 7 (by decide),a199.regs 0,a198.other 0 (by decide),cq198]
  have a200 := op209ed3 o a199.dest (a := acq tail + 24) (by rw [cq200]; exact replyAddr tail 24)
    (env.live a199.dest (by unfold AdminPC; decide) _ _ (.inl (bound 24 (by decide)))) rfl
  have di201 : R r (k+17) 6 = sp-136 := by
    rw [a200.other 6 (by decide),a199.regs 6,di199]
  have a201 := op209edb o a200.dest (a := sp-112)
    (by rw [di201,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a200.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have cq202 : R r (k+18) 7 + (R r (k+18) 0 <<< 0) = 0x1601000 + offset tail := by
    rw [a201.regs 7,a200.other 7 (by decide),a201.regs 0,a200.other 0 (by decide),cq200]
  have a202 := op209edf o a201.dest (a := acq tail + 16) (by rw [cq202]; exact replyAddr tail 16)
    (env.live a201.dest (by unfold AdminPC; decide) _ _ (.inl (bound 16 (by decide)))) rfl
  have di203 : R r (k+19) 6 = sp-136 := by
    rw [a202.other 6 (by decide),a201.regs 6,di201]
  have a203 := op209ee7 o a202.dest (a := sp-120)
    (by rw [di203,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a202.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have di204 : R r (k+20) 6 = sp-136 := by
    rw [a203.regs 6,di203]
  have a204 := op209eeb o a203.dest (a := sp-128)
    (by rw [di204,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.wr a203.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
  have last := a204.trace
  have tr203 := a203.trace.join last
  have tr202 := a202.trace.beforeStep tr203
  have tr201 := a201.trace.join tr202
  have tr200 := a200.trace.beforeStep tr201
  have tr199 := a199.trace.join tr200
  have tr198 := a198.trace.beforeStep tr199
  have tr197 := a197.trace.join tr198
  have tr196 := a196.trace.beforeStep tr197
  have tr195 := a195.trace.join tr196
  have tr194 := a194.trace.beforeStep tr195
  have tr193 := a193.trace.join tr194
  have tr192 := a192.trace.beforeStep tr193
  have tr191 := a191.trace.join tr192
  have tr : Trace r k (k+21) (fields (sp-136) 64) := by
    apply ((front.trans a190.trace).beforeStep tr191).allow
    unfold fields
    omega
  refine ⟨a204.dest,tr,⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨⟨?_,?_⟩,?_,?_,?_⟩⟩
  · have value : R r (k+7) 1 = D r (k+4) (acq tail + 0) 64 := by
      rw [a190.other 1 (by decide),a189.other 1 (by decide),a188.val]
    refine (tr192.load o (sp-136) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a191.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+20) 2 = D r (k+5) (acq tail + 8) 64 := by
      rw [a203.regs 2,a202.other 2 (by decide),a201.regs 2,a200.other 2 (by decide),a199.regs 2,a198.other 2 (by decide),
        a197.regs 2,a196.other 2 (by decide),a195.regs 2,a194.other 2 (by decide),a193.regs 2,a192.other 2 (by decide),
        a191.regs 2,a190.other 2 (by decide),a189.val]
    exact (a204.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+19) 0 = D r (k+18) (acq tail + 16) 64 := by
      rw [a202.val]
    refine (last.load o (sp-120) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a203.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+17) 1 = D r (k+16) (acq tail + 24) 64 := by
      rw [a200.val]
    refine (tr202.load o (sp-112) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a201.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+15) 1 = D r (k+14) (acq tail + 32) 64 := by
      rw [a198.val]
    refine (tr200.load o (sp-104) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a199.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+13) 1 = D r (k+12) (acq tail + 40) 64 := by
      rw [a196.val]
    refine (tr198.load o (sp-96) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a197.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+11) 1 = D r (k+10) (acq tail + 48) 64 := by
      rw [a194.val]
    refine (tr196.load o (sp-88) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a195.load (by omega) (by decide) (by decide)).trans value
  · have value : R r (k+9) 1 = D r (k+8) (acq tail + 56) 64 := by
      rw [a192.val]
    refine (tr194.load o (sp-80) 64 (by omega) (by unfold fields; omega)).trans ?_
    exact (a193.load (by omega) (by decide) (by decide)).trans value
  · rw [a204.regs 4,a203.regs 4,a202.other 4 (by decide),a201.regs 4,a200.other 4 (by decide),a199.regs 4,
      a198.other 4 (by decide),a197.regs 4,a196.other 4 (by decide),a195.regs 4,a194.other 4 (by decide),
      a193.regs 4,a192.other 4 (by decide),a191.regs 4,a190.other 4 (by decide),a189.other 4 (by decide),
      a188.other 4 (by decide),base.other 4 (by decide),a187.other 4 (by decide),a186.other 4 (by decide),a185.other 4 (by decide),
      b.ptr]
  · rw [a204.regs 5,a203.regs 5,a202.other 5 (by decide),a201.regs 5,a200.other 5 (by decide),a199.regs 5,
      a198.other 5 (by decide),a197.regs 5,a196.other 5 (by decide),a195.regs 5,a194.other 5 (by decide),
      a193.regs 5,a192.other 5 (by decide),a191.regs 5,a190.other 5 (by decide),bp]
  · rw [a204.regs 8,a203.regs 8,a202.other 8 (by decide),a201.regs 8,a200.other 8 (by decide),a199.regs 8,
      a198.other 8 (by decide),a197.regs 8,a196.other 8 (by decide),a195.regs 8,a194.other 8 (by decide),
      a193.regs 8,a192.other 8 (by decide),a191.regs 8,a190.other 8 (by decide),a189.other 8 (by decide),
      a188.other 8 (by decide),base.other 8 (by decide),a187.other 8 (by decide),a186.other 8 (by decide),a185.val]
  · rw [a204.regs 3,a203.regs 3,a202.other 3 (by decide),a201.regs 3,a200.other 3 (by decide),
      a199.regs 3,a198.other 3 (by decide),a197.regs 3,a196.other 3 (by decide),a195.regs 3,
      a194.other 3 (by decide),a193.regs 3,a192.other 3 (by decide),a191.regs 3,a190.other 3 (by decide),
      a189.other 3 (by decide),a188.other 3 (by decide),base.other 3 (by decide),a187.other 3 (by decide),a186.other 3 (by decide),
      a185.other 3 (by decide),b.phase]
  · rw [a204.regs 6,di204]

def Valid (r : KernelRun) (k : Nat) (sp : Word) (tail : H) :=
  D r k (sp-136) 16 = (index tail).setWidth 16 ∧
  D r k (sp-133) 8 = (owner tail).setWidth 8 ∧
  D r k (sp-134) 8 = 0 ∧ D r k (sp-132) 16 = 0

private theorem narrowCmp (x : Word) (v : BitVec n) (sz : n ≤ 32) (bd : x.toNat < 2^n) :
    (x.setWidth 32 ≠ v.setWidth 32) ↔ (v ≠ x.setWidth n) := by
  have hx : x.toNat < 2^32 := Nat.lt_of_lt_of_le bd (Nat.pow_le_pow_right (by decide) sz)
  have hv : v.toNat < 2^32 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) sz)
  simp only [Ne,←BitVec.toNat_inj,BitVec.toNat_setWidth,Nat.mod_eq_of_lt bd,
    Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hv,eq_comm]

theorem ownerBound (tail : H) : (owner tail).toNat < 2^8 := by
  unfold owner boolWord
  split <;> decide

private theorem validate (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209eef)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000) (b : CheckRegs r k sp tail) :
    ∃ l ok, Exit r l root sp ok ∧ Trace r k l noneAt ∧ (ok = true ↔ Valid r k sp tail) := by
  have stackMax := stackFloor_max
  have stackMin := stackFloor_min
  have off132 : (sp-132).toNat = sp.toNat-132 := subNat sp 132 (by omega)
  have off133 : (sp-133).toNat = sp.toNat-133 := subNat sp 133 (by omega)
  have off134 : (sp-134).toNat = sp.toNat-134 := subNat sp 134 (by omega)
  have off136 : (sp-136).toNat = sp.toNat-136 := subNat sp 136 (by omega)
  have a := op209eef o h (a := sp-136)
    (by rw [b.reply]; exact BitVec.add_zero _)
    (env.live h (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩)) rfl
  obtain ⟨c,fc⟩ := op209ef2 o a.dest
  have idTest : cc (stage r (k+2)) 5 = decide (D r k (sp-136) 16 ≠ (index tail).setWidth 16) := by
    rw [cc,fc,cmpNE,a.other 8 (by decide),b.idx,a.val,narrow _ (by decide),Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    exact narrowCmp _ _ (by decide) (by have := indexBound tail; omega)
  have ptr : R r (k+2) 4 = sp-216 := by rw [c.regs 4,a.other 4 (by decide),b.ptr]
  have tr := a.trace.trans c.trace
  by_cases idOk : D r k (sp-136) 16 = (index tail).setWidth 16
  case neg =>
    have j := op209ef5 o c.dest true (idTest.trans (decide_eq_true idOk))
    have x := op209f16 o j.dest
    exact ⟨_,false,⟨x.dest,(x.other 4 (by decide)).trans ((j.regs _).trans ptr),x.val⟩,
      (tr.trans j.trace).trans x.trace,fun t => False.elim (Bool.false_ne_true t),
      fun v => False.elim (idOk v.1)⟩
  have d := op209ef5 o c.dest false (idTest.trans (decide_eq_false (fun ne => ne idOk)))
  have t3 := tr.trans d.trace
  have si : R r (k+3) 6 = sp-136 := by
    rw [d.regs 6,c.regs 6,a.other 6 (by decide),b.reply]
  have e := op209ef7 o d.dest (a := sp-133)
    (by rw [si,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live d.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
    (noLoad t3 o _ _ (by omega))
  obtain ⟨f,ff⟩ := op209efb o e.dest
  have flagTest : cc (stage r (k+5)) 5 = decide (D r k (sp-133) 8 ≠ (owner tail).setWidth 8) := by
    rw [cc,ff,cmpNE,e.other 3 (by decide),d.regs 3,c.regs 3,a.other 3 (by decide),b.phase,
      e.val,narrow _ (by decide),Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact narrowCmp _ _ (by decide) (ownerBound tail)
  have ptr5 : R r (k+5) 4 = sp-216 := by rw [f.regs 4,e.other 4 (by decide),d.regs 4,ptr]
  have t5 := (t3.trans e.trace).trans f.trace
  by_cases flagsOk : D r k (sp-133) 8 = (owner tail).setWidth 8
  case neg =>
    have j := op209efd o f.dest true (flagTest.trans (decide_eq_true flagsOk))
    have x := op209f16 o j.dest
    exact ⟨_,false,⟨x.dest,(x.other 4 (by decide)).trans ((j.regs _).trans ptr5),x.val⟩,
      (t5.trans j.trace).trans x.trace,fun t => False.elim (Bool.false_ne_true t),
      fun v => False.elim (flagsOk v.2.1)⟩
  have g := op209efd o f.dest false (flagTest.trans (decide_eq_false (fun ne => ne flagsOk)))
  have t6 := t5.trans g.trace
  have si6 : R r (k+6) 6 = sp-136 := by rw [g.regs 6,f.regs 6,e.other 6 (by decide),si]
  obtain ⟨m,fm⟩ := op209eff o g.dest (a := sp-134)
    (by rw [si6,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live g.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
    (noLoad t6 o _ _ (by omega))
  obtain ⟨n,fn0⟩ := op209f03 o m.dest
  have statusTest : cc (stage r (k+8)) 5 = decide (D r k (sp-134) 8 ≠ 0) := by
    rw [fn0,cc,fm,cmpNE]
  have t8 := (t6.trans m.trace).trans n.trace
  by_cases statusOk : D r k (sp-134) 8 = 0
  case neg =>
    have j := op209f08 o n.dest true (statusTest.trans (decide_eq_true statusOk))
    refine ⟨_,false,⟨j.dest,?_,(j.regs _).trans n.val⟩,t8.trans j.trace,
      fun t => False.elim (Bool.false_ne_true t),fun v => False.elim (statusOk v.2.2.1)⟩
    rw [j.regs 4,n.other 4 (by decide),m.regs 4,g.regs 4,ptr5]
  have j := op209f08 o n.dest false (statusTest.trans (decide_eq_false (fun ne => ne statusOk)))
  have q := op209f0a o j.dest
  have t10 := (t8.trans j.trace).trans q.trace
  obtain ⟨s,fs⟩ := op209f0c o q.dest (a := sp-132)
    (by rw [q.other 6 (by decide),j.regs 6,n.other 6 (by decide),m.regs 6,si6,
      BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl)
    (env.live q.dest (by unfold AdminPC; decide) _ _ (.inl ⟨by omega,by omega⟩))
    (noLoad t10 o _ _ (by omega))
  have u := op209f11 o s.dest
  have v := op209f14 o u.dest
  have ext : cc (stage r (k+11)) 4 = decide (D r k (sp-132) 16 = 0) := by rw [cc,fs,cmpE]
  refine ⟨_,decide (D r k (sp-132) 16 = 0),⟨v.dest,?_,?_⟩,
    ((t10.trans s.trace).trans u.trace).trans v.trace,?_⟩
  · rw [v.regs 4,u.other 4 (by decide),s.regs 4,q.other 4 (by decide),j.regs 4,
      n.other 4 (by decide),m.regs 4,g.regs 4,ptr5]
  · rw [v.regs 0,u.val,ext,s.regs 0,q.val]
    exact setWord _
  · rw [decide_eq_true_eq]
    exact ⟨fun h => ⟨idOk,flagsOk,statusOk,h⟩,fun w => w.2.2.2⟩

private theorem keepReply (o : Ordinary r) (lo : stackFloor + 0x100 ≤ sp.toNat)
    (hi : sp.toNat+8 ≤ 0x1600000) (tr : Trace r l u noneAt) (copy : Copied r k l sp tail)
    (ans : ok = true ↔ Valid r l sp tail) :
    Copied r k u sp tail ∧ (ok = true ↔ Valid r u sp tail) := by
  have stackMin := stackFloor_min
  have same (d : Nat) (hd : 80 ≤ d ∧ d ≤ 136) (n : Nat) (hn : n ≤ 64) :
      D r u (sp-BitVec.ofNat 64 d) n = D r l (sp-BitVec.ofNat 64 d) n := by
    have := subNat sp d (by omega)
    exact tr.load o _ _ (by omega) (by intro _ _; exact fun h => h)
  constructor
  · exact ⟨
      (same 136 (by decide) 64 (by decide)).trans copy.word0,
      (same 128 (by decide) 64 (by decide)).trans copy.word1,
      (same 120 (by decide) 64 (by decide)).trans copy.word2,
      (same 112 (by decide) 64 (by decide)).trans copy.word3,
      (same 104 (by decide) 64 (by decide)).trans copy.word4,
      (same 96 (by decide) 64 (by decide)).trans copy.word5,
      (same 88 (by decide) 64 (by decide)).trans copy.word6,
      (same 80 (by decide) 64 (by decide)).trans copy.word7⟩
  · unfold Valid
    erw [same 136 (by decide) 16 (by decide),same 133 (by decide) 8 (by decide),
        same 134 (by decide) 8 (by decide),same 132 (by decide) 16 (by decide)]
    exact ans

def Retry (r : KernelRun) (k : Nat) (root start : Word) (tail : H) :=
  Reached r k root 0x209e50 ∧ ¬Match r k tail ∧ ¬Expired r (k+4) start

def PollPath (r : KernelRun) (k l : Nat) (root sp start : Word) (tail : H) (fuel : Nat) (ok : Bool) :=
  ∃ i, i ≤ fuel ∧ (∀ j, j < i → Retry r (k+30*j) root start tail) ∧
    let t := k+30*i
    Reached r t root 0x209e50 ∧
    ((Match r t tail ∧ Copied r (t+4) l sp tail ∧ (ok = true ↔ Valid r l sp tail)) ∨
     (¬Match r t tail ∧ ok = false ∧ (Expired r (t+4) start ∨ i = fuel) ∧
      Trace r k l (StackPart (sp-216))))

def PollMask (sp x : Word) := StackPart (sp-216) x ∨ fields (sp-136) 64 x

private theorem poll (o : Ordinary r) (env : Env r root) (h : Reached r k root 0x209e50)
    (lo : stackFloor + 0x100 ≤ sp.toNat) (hi : sp.toNat+8 ≤ 0x1600000)
    (b : PollRegs r k sp tail start fuel) (bd : fuel < 0xffffffff)
    (idx : D r k (sp-200) 64 = index tail) (reply : D r k (sp-208) 64 = sp-136) :
    ∃ l ok, Exit r l root sp ok ∧ Trace r k l (PollMask sp) ∧
      PollPath r k l root sp start tail fuel ok := by
  have stackMin := stackFloor_min
  have off200 : (sp-200).toNat = sp.toNat-200 := subNat sp 200 (by omega)
  have off208 : (sp-208).toNat = sp.toNat-208 := subNat sp 208 (by omega)
  have off216 : (sp-216).toNat = sp.toNat-216 := subNat sp 216 (by omega)
  induction fuel using Nat.strongRecOn generalizing k with
  | ind fuel ih =>
    obtain ⟨a,ta,sa⟩ := checkPhase o env h b
    by_cases ready : Match r k tail
    · rw [ite_eq_left ready] at a
      obtain ⟨c,tc,copy,sc⟩ := copyReply o env a lo hi sa
        ((ta.load o (sp-200) 64 (by omega) (by intro _ _; exact fun h => h)).trans idx)
        ((ta.load o (sp-208) 64 (by omega) (by intro _ _; exact fun h => h)).trans reply)
      obtain ⟨l,ok,z,tz,ans⟩ := validate o env c lo hi sc
      exact ⟨l,ok,z,((ta.beforeStep tc).afterStep tz).allow (fun _ => Or.inr),0,Nat.zero_le _,
        by intros; omega,h,.inl ⟨ready,keepReply o lo hi tz copy ans⟩⟩
    rw [ite_eq_right ready] at a
    rcases delay o env a lo hi sa bd with ⟨why,l,t,z⟩|⟨short,more,c,tc,sc⟩
    · exact ⟨l,false,z,(ta.beforeStep t).allow (fun _ => Or.inl),0,Nat.zero_le _,by intros; omega,h,
        .inr ⟨ready,rfl,why.imp_right Eq.symm,ta.beforeStep t⟩⟩
    have pre := ta.beforeStep tc
    obtain ⟨l,ok,z,t,i,limit,prev,term⟩ := ih (fuel-1) (by omega) c sc (by omega)
      ((pre.load o (sp-200) 64 (by omega) (by unfold StackPart fields; omega)).trans idx)
      ((pre.load o (sp-208) 64 (by omega) (by unfold StackPart fields; omega)).trans reply)
    refine ⟨l,ok,z,(pre.allow (fun _ => Or.inl)).trans t,i+1,by omega,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact ⟨h,ready,short⟩
      | succ j =>
        rw [show k+30*(j+1) = k+4+26+30*j by omega]
        exact prev j (by omega)
    · rw [show k+30*(i+1) = k+4+26+30*i by omega]
      exact ⟨term.1,term.2.imp_right fun v => ⟨v.1,v.2.1,v.2.2.1.imp_right (fun _ => by omega),
        pre.trans v.2.2.2⟩⟩

private theorem PollPath.finish (o : Ordinary r) (lo : stackFloor + 0x100 ≤ sp.toNat)
    (hi : sp.toNat+8 ≤ 0x1600000) (path : PollPath r k l root sp start tail fuel ok)
    (tr : Trace r l u noneAt) : PollPath r k u root sp start tail fuel ok := by
  obtain ⟨i,bd,prev,pc,z⟩ := path
  refine ⟨i,bd,prev,pc,?_⟩
  rcases z with ⟨phase,copy,ans⟩|⟨miss,fail,why,t⟩
  · exact .inl ⟨phase,keepReply o lo hi tr copy ans⟩
  · exact .inr ⟨miss,fail,why,t.afterStep tr⟩

private theorem restore (o : Ordinary r) (env : Env r root) (c : AdminCall r k root sp sq)
    (front : Trace r k (k+8) (StackPart (sp-144))) (saved : SavedFrame r k (k+8) sp)
    (work : Trace r (k+8) l (Work sp)) (z : Exit r l root sp ok) :
    AbiReturn r k (l+8) root (sp-144) (resume sq) (boolWord ok) (AdminMask sp) ∧
      Trace r l (l+8) noneAt := by
  have stackMin := stackFloor_min
  have lo := c.lo
  have hi := c.hi
  have off69 : (sp-69).toNat = sp.toNat-69 := subNat sp 69 (by omega)
  have off72 : (sp-72).toNat = sp.toNat-72 := subNat sp 72 (by omega)
  have off136 : (sp-136).toNat = sp.toNat-136 := subNat sp 136 (by omega)
  have off144 : (sp-144).toNat = sp.toNat-144 := subNat sp 144 (by omega)
  have off152 : (sp-152).toNat = sp.toNat-152 := subNat sp 152 (by omega)
  have off160 : (sp-160).toNat = sp.toNat-160 := subNat sp 160 (by omega)
  have off168 : (sp-168).toNat = sp.toNat-168 := subNat sp 168 (by omega)
  have off176 : (sp-176).toNat = sp.toNat-176 := subNat sp 176 (by omega)
  have off184 : (sp-184).toNat = sp.toNat-184 := subNat sp 184 (by omega)
  have off192 : (sp-192).toNat = sp.toNat-192 := subNat sp 192 (by omega)
  have keep (a : Word) (bottom : (sp-192).toNat ≤ a.toNat) (top : a.toNat+8 ≤ (sp-136).toNat) :
      D r l a 64 = D r (k+8) a 64 := by
    apply work.load o _ _ (by omega)
    simp [fields,Work,StackPart,AdminIO]
    omega
  have addr := (keep (sp-144) (by omega) (by omega)).trans
    ((front.load o (sp-144) 64 (by omega) (by unfold StackPart fields; omega)).trans c.top)
  have tr : Trace r k l (AdminMask sp) := by
    refine (front.allow (fun _ => Or.inl)).trans (work.allow ?_)
    intro x hx
    unfold Work StackPart at hx
    unfold StackPart
    rcases hx with h|h
    · left; omega
    · exact .inr h
  have a218 := op209f18 o z.pc
  have pre218 := a218.trace
  have pos219 : R r (l+1) 4 = sp-192 := by
    rw [a218.val,z.ptr,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a219,t219⟩ := op209f1c o a218.dest pos219 (w := R r k 3)
    ⟨env.cell a218.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre218 o _ _ (by omega)).trans ((keep (sp-192) (by omega) (by omega)).trans saved.bx)⟩
  have pre219 := pre218.trans t219
  have pos220 : R r (l+2) 4 = sp-184 := by
    rw [popPtr a219,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a220,t220⟩ := op209f1d o a219.dest pos220 (w := R r k 12)
    ⟨env.cell a219.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre219 o _ _ (by omega)).trans ((keep (sp-184) (by omega) (by omega)).trans saved.r12)⟩
  have pre220 := pre219.trans t220
  have pos221 : R r (l+3) 4 = sp-176 := by
    rw [popPtr a220,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a221,t221⟩ := op209f1f o a220.dest pos221 (w := R r k 13)
    ⟨env.cell a220.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre220 o _ _ (by omega)).trans ((keep (sp-176) (by omega) (by omega)).trans saved.r13)⟩
  have pre221 := pre220.trans t221
  have pos222 : R r (l+4) 4 = sp-168 := by
    rw [popPtr a221,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a222,t222⟩ := op209f21 o a221.dest pos222 (w := R r k 14)
    ⟨env.cell a221.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre221 o _ _ (by omega)).trans ((keep (sp-168) (by omega) (by omega)).trans saved.r14)⟩
  have pre222 := pre221.trans t222
  have pos223 : R r (l+5) 4 = sp-160 := by
    rw [popPtr a222,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a223,t223⟩ := op209f23 o a222.dest pos223 (w := R r k 15)
    ⟨env.cell a222.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre222 o _ _ (by omega)).trans ((keep (sp-160) (by omega) (by omega)).trans saved.r15)⟩
  have pre223 := pre222.trans t223
  have pos224 : R r (l+6) 4 = sp-152 := by
    rw [popPtr a223,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  obtain ⟨a224,t224⟩ := op209f25 o a223.dest pos224 (w := R r k 5)
    ⟨env.cell a223.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre223 o _ _ (by omega)).trans ((keep (sp-152) (by omega) (by omega)).trans saved.bp)⟩
  have pre224 := pre223.trans t224
  have pos : R r (l+7) 4 = sp-144 := by
    rw [popPtr a224,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]; rfl
  have a225 := op209f26 o a224.dest pos (ret := resume sq)
    ⟨env.cell a224.dest (by unfold AdminPC; decide) _ (by omega) (by omega),
      (noLoad pre224 o _ _ (by omega)).trans addr⟩ (by cases sq <;> decide)
  have suffix := pre224.trans a225.trace
  refine ⟨⟨⟨a225.dest,tr.afterStep suffix,a225.val,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩,suffix⟩
  · rw [a225.other 0 (by decide),popRegs a224 0 (by decide) (by decide),popRegs a223 0 (by decide) (by decide),
      popRegs a222 0 (by decide) (by decide),popRegs a221 0 (by decide) (by decide),popRegs a220 0 (by decide) (by decide),
      popRegs a219 0 (by decide) (by decide),a218.other 0 (by decide),z.ans]
  · rw [a225.other 3 (by decide),popRegs a224 3 (by decide) (by decide),popRegs a223 3 (by decide) (by decide),
      popRegs a222 3 (by decide) (by decide),popRegs a221 3 (by decide) (by decide),popRegs a220 3 (by decide) (by decide),
      popVal a219]
  · rw [a225.other 5 (by decide),popVal a224]
  · rw [a225.other 12 (by decide),popRegs a224 12 (by decide) (by decide),popRegs a223 12 (by decide) (by decide),
      popRegs a222 12 (by decide) (by decide),popRegs a221 12 (by decide) (by decide),popVal a220]
  · rw [a225.other 13 (by decide),popRegs a224 13 (by decide) (by decide),popRegs a223 13 (by decide) (by decide),
      popRegs a222 13 (by decide) (by decide),popVal a221]
  · rw [a225.other 14 (by decide),popRegs a224 14 (by decide) (by decide),popRegs a223 14 (by decide) (by decide),
      popVal a222]
  · rw [a225.other 15 (by decide),popRegs a224 15 (by decide) (by decide),popVal a223]

structure Outcome (r : KernelRun) (k l : Nat) (root sp : Word) (ok : Bool) : Prop where
  submitted : Submission r k sp (D r k aqTail 16)
  next : D r l aqTail 16 = D r k aqTail 16 + 1
  polls : PollPath r (k+149) l root sp (clockValue r (k+117)) (D r k aqTail 16) 999999 ok

theorem admin_submit_full (o : Ordinary r) (env : Env r root) (c : AdminCall r k root sp sq) :
    ∃ l ok, AbiReturn r k l root (sp-144) (resume sq) (boolWord ok) (AdminMask sp) ∧
      Outcome r k l root sp ok := by
  have stackMin := stackFloor_min
  have lo := c.lo
  have hi := c.hi
  have off136 : (sp-136).toNat = sp.toNat-136 := subNat sp 136 (by omega)
  have off192 : (sp-192).toNat = sp.toNat-192 := subNat sp 192 (by omega)
  have off216 : (sp-216).toNat = sp.toNat-216 := subNat sp 216 (by omega)
  obtain ⟨a,sa,issued,front,saved,work⟩ := submit o env c rfl
  obtain ⟨b,tb,sb,idx,reply⟩ := beginPoll o env a lo hi sa
  obtain ⟨l,ok,z,t,path⟩ := poll o env b lo hi sb (by decide) idx reply
  have post := tb.join t
  have core : Trace r (k+8) l (Work sp) := by
    refine work.trans (post.allow ?_)
    intro x hx
    rcases hx with h|h|h
    · exact .inl h
    · left
      unfold StackPart at *
      omega
    · exact .inr (.inl h)
  obtain ⟨out,suffix⟩ := restore o env c front saved core z
  have next := ((post.afterStep suffix).load o aqTail 16 (by decide)
    (by simp [PollMask,StackPart,fields,aqTail]; omega)).trans sa.next
  exact ⟨_,ok,out,issued,next,path.finish o lo hi suffix⟩

theorem admin_submit (o : Ordinary r) (env : Env r root) (c : AdminCall r k root sp sq) :
    ∃ l ok, AbiReturn r k l root (sp-144) (resume sq) (boolWord ok) (AdminMask sp) := by
  obtain ⟨l,ok,z,_⟩ := admin_submit_full o env c
  exact ⟨l,ok,z⟩

set_option maxHeartbeats 500000
set_option maxRecDepth 1024

theorem Outcome.decision (out : Outcome r k l root sp ok) :
    let original := D r k aqTail 16
    let clock := clockValue r (k+117)
    ∃ i, i < 1000000 ∧
      (∀ j, j < i → Retry r (k+149+30*j) root clock original) ∧
      let t := k+149+30*i
      (ok = true ↔ Match r t original ∧ Valid r l sp original) ∧
      (Match r t original → Copied r (t+4) l sp original) ∧
      (¬ Match r t original → ok = false ∧ (Expired r (t+4) clock ∨ i = 999999)) := by
  obtain ⟨i,bd,prev,_,last⟩ := out.polls
  refine ⟨i,by omega,prev,?_⟩
  rcases last with ⟨ready,copy,answer⟩|⟨miss,fail,why,_⟩
  · exact ⟨⟨fun yes => ⟨ready,answer.mp yes⟩,fun v => answer.mpr v.2⟩,
      fun _ => copy,fun no => False.elim (no ready)⟩
  · exact ⟨⟨fun yes => False.elim (Bool.false_ne_true (fail.symm.trans yes)),
      fun v => False.elim (miss v.1)⟩,fun yes => False.elim (miss yes),fun _ => ⟨fail,why⟩⟩

end JobChannel.HTTPS.Agent.Low.NicAdmin
