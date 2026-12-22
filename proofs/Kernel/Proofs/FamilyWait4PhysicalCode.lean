import Kernel.Proofs.FamilyWait4RxCheckCopy
import Kernel.Proofs.NicAdminMacPhysKeep
import Kernel.Proofs.SysTransitionReadParkTyped

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k j n m : Nat}
  {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop} {x z : View} {Q R : View → Prop}
  {S : Addr} {b c : PlatformState} {o : StepObs}

def ReleaseKc (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) (t : Fin 16) : Check :=
  fun s a c o => TameKcR C (fun p => PhysKeep p ∧ ¬ Direct.FamilyWait4.FreeWin t.val p) e sig s a c o ∧
    ((Schedule.stateWord a.cpu.external t = 3 ∧ Direct.ProcessRun.ProcStore a c t 688 (0#64)) ∨
      (Schedule.stateWord a.cpu.external t = 0 ∧ Direct.ProcessRun.ProcStore a c t 696 (0#32))) ∧
    Direct.ProcessRun.RoleStep a c

def WaitKcP (C : Prop) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun s a c o => TameKcR C PhysKeep e sig s a c o ∨ ∃ t : Fin 16, ReleaseKc C e sig t s a c o

theorem WaitKcP.pause {C : Prop} (q : Trap.Interruption w e sig j b c o) :
    WaitKcP C e sig j b c o :=
  .inl (TameKcR.pause q fun _ hp => PhysKeep.nmi hp)

omit [Kernel.Proofs.NetworkConfig] in
theorem storeWin (i : Fin 16) {off nb : Nat} (v : BitVec nb) (lo : 688 ≤ off)
    (hi : off + nb/8 ≤ 700) {q : Addr} {u : UInt8}
    (mem : (q,u) ∈ (Write.store (Direct.ProcessRun.fieldAddr i off) v).journal) :
    Direct.FamilyWait4.FreeWin i.val q := by
  obtain ⟨j,hj,rfl,_⟩ := (BusMemory.entry_iff _ q v u).mp mem
  have := i.isLt
  have e1 : (Direct.ProcessRun.fieldAddr i off + BitVec.ofNat 64 j).toNat =
      0x20d210 + 912 * i.val + off + j := by
    rw [BitVec.toNat_add,Direct.ProcessRun.field_nat i (by omega),BitVec.toNat_ofNat]
    omega
  unfold Direct.FamilyWait4.FreeWin
  rw [Direct.FamilyWait4.slot_toNat i.isLt,e1]
  omega

theorem stackCodeP {n : Nat} {Q : View → Prop} {z : View} (hw : valid w)
    (safe : Direct.HighCert.Protects w J) (h : StackCopy.SCertX n z Q)
    (sh : Direct.HighCert.Shadow w z x) :
    TrapCodeX D J w e sig (WaitKcP C e sig) n x (fun y => ∃ z, Q z ∧ Direct.HighCert.Shadow w z y) :=
  (ATrackC.trapCodeXR (HighCert.ATrackX.ofStack (K := PhysKeep) h phys_kstack).toC sh hw safe).mono .inl

theorem freeCodeP {C : Prop} (hk : k < 16) (pc0 : x.pc = 0x201ced)
    (bx : x.regs[3] = Direct.FamilyWait4.slot k)
    (z3 : memLoad x.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 3#32) :
    TrapCodeX D J w e sig (ReleaseKc C e sig ⟨k,hk⟩) 2 x (fun y => y.pc = 0x201cfb ∧ y.regs = x.regs ∧
      y.flags = x.flags ∧ y.ram = Direct.FamilyWait4.freeRam x.ram k) := by
  have i3 : x.reg ((3#4 : BitVec 4).setWidth 5) = Direct.FamilyWait4.slot k := bx
  have g1 : Inside Workspace (Direct.FamilyWait4.slot k + BitVec.ofNat 64 0) 8 :=
    FamilyWait4.slot_workspace hk (by omega)
  have g2 : Inside Workspace (Direct.FamilyWait4.slot k + BitVec.ofNat 64 8) 4 :=
    FamilyWait4.slot_workspace hk (by omega)
  have gx1 : (Form.storeImm 0x48 (.base 3 .none) 0).guard x := by
    change Inside Workspace (x.reg ((3#4 : BitVec 4).setWidth 5) + Disp.value .none) 8
    rw [i3]
    simpa [Disp.value] using g1
  have w1 : ∀ s, ((Form.storeImm 0x48 (.base 3 .none) 0).eval x s).write =
      .store (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 0#64 := fun _ => by
    change Write.store (x.reg ((3#4 : BitVec 4).setWidth 5) + Disp.value .none)
      ((0 : BitVec 32).signExtend 64) = _
    rw [i3,← slot_field hk]
    simp [Disp.value]
  have o1 := HighCert.Origin.direct (D := D) (J := J) (x := Direct.HighCert.mask w x)
    FamilyWait4.ip201ced
  refine .step (.direct FamilyWait4.ip201ced) (o1.publicAt (Direct.HighCert.Shadow.masked w x) gx1)
    (by decide +kernel) (by unfold StackCopy.RxSiteAt; exact .inl (by decide +kernel)) (fun step => ⟨⟨⟨fun q u mem => ?_,step.mxKeeps fun _ h => h⟩,
      fun _ => trap_readsDirect step FamilyWait4.ip201ced⟩,
      .inl ⟨(Direct.ProcessRun.field_load _ ⟨k,hk⟩ (off := 688) (by decide)).trans
        ((Direct.ProcessRun.role_read (step.same.mem.mono fun _ hp =>
          Direct.HighCert.Support.inputs D (.inl (Direct.ProcessRun.role_workspace hp)))
          ⟨k,hk⟩ (by decide) (by decide)).trans z3),storeRoles step _ _ (w1 _)⟩,
      (Direct.ProcessRun.RoleStep.release (storeRoles step _ _ (w1 _))).1⟩) pc0 gx1 fun s1 _ => ?_
  · obtain ⟨_,issued,_⟩ := step.bus
    rw [issued.log,w1] at mem
    exact fun h => h.2 (storeWin ⟨k,hk⟩ 0#64 (by decide) (by decide) mem)
  have r1 : ((Form.storeImm 0x48 (.base 3 .none) 0).eval x s1).write.ram x.ram =
      memStore x.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 0#64 := by
    rw [w1]
    rfl
  have pc1 : ((Form.storeImm 0x48 (.base 3 .none) 0).eval x s1).pc = 0x201cf4 := by
    change x.pc + BitVec.ofNat 64 (7 + (AddrMode.base 3 .none).tail.length) = _
    rw [pc0]
    decide
  generalize hx1 : ((Form.storeImm 0x48 (.base 3 .none) 0).eval x s1).apply x = x1
  have x1regs : x1.regs = x.regs := by rw [← hx1]; rfl
  have x1flags : x1.flags = x.flags := by rw [← hx1]; rfl
  have x1ram : x1.ram = memStore x.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 0#64 := by
    rw [← hx1,← r1]
    rfl
  have x1pc : x1.pc = 0x201cf4 := by rw [← hx1,← pc1]; rfl
  have j3 : x1.reg ((3#4 : BitVec 4).setWidth 5) = Direct.FamilyWait4.slot k := by
    rw [← i3]
    unfold View.reg
    rw [x1regs]
  have gx2 : (Form.legacyStoreImm32 (.base 3 (.d8 8)) 0).guard x1 := by
    change Inside Workspace (x1.reg ((3#4 : BitVec 4).setWidth 5) + Disp.value (.d8 8)) 4
    rw [j3]
    simpa [Disp.value] using g2
  have w2 : ∀ s, ((Form.legacyStoreImm32 (.base 3 (.d8 8)) 0).eval x1 s).write =
      .store (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 696) 0#32 := fun _ => by
    change Write.store (x1.reg ((3#4 : BitVec 4).setWidth 5) + Disp.value (.d8 8))
      ((0 : BitVec 32).signExtend 32) = _
    rw [j3,← slot_parent hk]
    simp [Disp.value]
  have o2 := HighCert.Origin.direct (D := D) (J := J) (x := Direct.HighCert.mask w x1)
    FamilyWait4.ip201cf4
  refine .step (.direct FamilyWait4.ip201cf4) (o2.publicAt (Direct.HighCert.Shadow.masked w x1) gx2)
    (by decide +kernel) (by unfold StackCopy.RxSiteAt; exact .inl (by decide +kernel)) (fun step => ⟨⟨⟨fun q u mem => ?_,step.mxKeeps fun _ h => h⟩,
      fun _ => trap_readsDirect step FamilyWait4.ip201cf4⟩,?_,?_⟩)
    x1pc gx2 fun s2 _ => .done ⟨?_,?_,?_,?_⟩
  · obtain ⟨_,issued,_⟩ := step.bus
    rw [issued.log,w2] at mem
    exact fun h => h.2 (storeWin ⟨k,hk⟩ 0#32 (by decide) (by decide) mem)
  · have fr : Frame Direct.ProcessRun.RoleBytes x1.ram _ :=
      step.same.mem.mono fun _ hp =>
        Direct.HighCert.Support.inputs D (.inl (Direct.ProcessRun.role_workspace hp))
    have z : memLoad x1.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 0#32 := by
      rw [x1ram]
      exact zeroState x.ram ⟨k,hk⟩
    exact .inr ⟨(Direct.ProcessRun.field_load _ ⟨k,hk⟩ (off := 688) (by decide)).trans
      ((Direct.ProcessRun.role_read fr ⟨k,hk⟩ (by decide) (by decide)).trans z),
      storeRoles step _ _ (w2 _)⟩
  · have fr : Frame Direct.ProcessRun.RoleBytes x1.ram _ :=
      step.same.mem.mono fun _ hp =>
        Direct.HighCert.Support.inputs D (.inl (Direct.ProcessRun.role_workspace hp))
    have z : memLoad x1.ram (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 = 0#32 := by
      rw [x1ram]
      exact zeroState x.ram ⟨k,hk⟩
    have free := (Direct.ProcessRun.role_read fr ⟨k,hk⟩ (off := 688) (by decide)
      (by decide)).trans z
    exact Direct.ProcessRun.RoleStep.prepare (storeRoles step _ _ (w2 _)) (by decide) (by decide)
      (UInt32.toBitVec_inj.mp free)
  · change x1.pc + BitVec.ofNat 64 (6 + (AddrMode.base 3 (.d8 8)).tail.length) = _
    rw [x1pc]
    decide
  · exact x1regs
  · exact x1flags
  · change ((Form.legacyStoreImm32 (.base 3 (.d8 8)) 0).eval x1 s2).write.ram x1.ram = _
    rw [w2,x1ram]
    unfold Direct.FamilyWait4.freeRam
    rw [slot_parent' hk,slot_field hk]
    rfl

end Kernel.Proofs.Direct.SlotModel.SysTransition
