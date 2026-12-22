import Kernel.Proofs.PrepMsrKillFamily
import Kernel.Proofs.FamilyWait4PhysicalWhole
import Kernel.Proofs.FamilyWait4Whole

namespace Kernel.Proofs.Direct.FamilyWait4
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

theorem noSelected {m : Ram} {p si : Addr}
    (noChild : ∀ i : Fin 16, SlotModel.Kill.stateWord m i ≠ 0 → SlotModel.Kill.parentWord m i ≠ 1)
    (pid : callerPid m p = 1) : ∀ left k, k + left ≤ 16 →
      anySelected m p si left k = false ∧ firstZombie m p si left k = none
  | 0, _, _ => ⟨rfl,rfl⟩
  | left+1, k, h => by
    have ih := noSelected (si := si) noChild pid left (k+1) (by omega)
    have hk : k < 16 := by omega
    have ns : ¬ Selected m p si k := by
      rintro ⟨st,par,_⟩
      have st' : SlotModel.Kill.stateWord m ⟨k,hk⟩ ≠ 0 := by
        show memLoad m (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 688) 32 ≠ 0
        rw [← SlotModel.SysTransition.slot_field hk]
        exact st
      apply noChild ⟨k,hk⟩ st'
      show memLoad m (Direct.ProcessRun.fieldAddr ⟨k,hk⟩ 696) 32 = 1
      rw [← SlotModel.SysTransition.slot_parent' hk]
      exact par.trans pid
    unfold anySelected firstZombie
    simp [ns,ih.1,ih.2]

end Kernel.Proofs.Direct.FamilyWait4

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.FamilyWait4 (Stack pushRam firstZombie anySelected noneResult Below callerPid)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {D : Addr → Prop} {J : Addr → UInt8 → Prop} {x : View} {S : Addr} {i : Fin 16}

theorem entryLoad (hw : valid w) (stack : Stack S) {a : Addr} (lo : 0x20d000 ≤ a.toNat)
    (hi : a.toNat + 4 ≤ 0x211d60) :
    memLoad (pushRam S (Direct.HighCert.mask w x)) a 32 = memLoad x.ram a 32 := by
  have pf := Direct.FamilyWait4.push_frame stack (Direct.HighCert.mask w x)
  have sh := Direct.HighCert.Shadow.masked w x
  have i1 : Inside (fun p => ¬ Below S p) a (32/8) :=
    ⟨by omega,by omega,fun p l h => by
      unfold Below
      rcases stack with rfl | rfl | rfl <;> simp only [BitVec.reduceToNat] <;> omega⟩
  have i2 : Inside (fun p => ¬ w.inPayload 3 p) a (32/8) :=
    ⟨by omega,by omega,fun p l h key => by
      rw [payload_iff hw] at key
      omega⟩
  exact (pf.load i1).trans (sh.mem.load i2).symm

theorem proc_pid (i : Fin 16) :
    Transport.proc KernelLinkMap.pinned i + 0x2b4 = Direct.ProcessRun.fieldAddr i 692 := by
  apply BitVec.eq_of_toNat_eq
  have := i.isLt
  rw [BitVec.toNat_add,proc_nat,Direct.ProcessRun.field_nat i (by decide)]
  simp only [BitVec.reduceToNat]
  omega

theorem scanNoChild (hw : valid w) (stack : Stack S)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (noChild : ∀ v : Fin 16, Kill.stateWord x.ram v ≠ 0 → Kill.parentWord x.ram v ≠ 1)
    (pid : Kill.pidWord x.ram i = 1) :
    firstZombie (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = none ∧
      anySelected (pushRam S (Direct.HighCert.mask w x)) x.regs[7] x.regs[6] 16 0 = false := by
  have fl (v : Fin 16) (off : Nat) (ho : off + 4 ≤ 912) :
      memLoad (pushRam S (Direct.HighCert.mask w x)) (Direct.ProcessRun.fieldAddr v off) 32 =
        memLoad x.ram (Direct.ProcessRun.fieldAddr v off) 32 := by
    have fn := Direct.ProcessRun.field_nat v (off := off) (by omega)
    have := v.isLt
    exact entryLoad hw stack (by rw [fn]; omega) (by rw [fn]; omega)
  have nc : ∀ v : Fin 16, Kill.stateWord (pushRam S (Direct.HighCert.mask w x)) v ≠ 0 →
      Kill.parentWord (pushRam S (Direct.HighCert.mask w x)) v ≠ 1 := fun v st par =>
    noChild v (fun h0 => st ((fl v 688 (by decide)).trans h0))
      ((fl v 696 (by decide)).symm.trans par)
  have pc : callerPid (pushRam S (Direct.HighCert.mask w x)) x.regs[7] = 1 := by
    unfold callerPid
    rw [proc,proc_pid,fl i 692 (by decide)]
    exact pid
  have r := Direct.FamilyWait4.noSelected (si := x.regs[6]) nc pc 16 0 (by decide)
  exact ⟨r.2,r.1⟩

variable [Kernel.Proofs.NetworkConfig]

theorem codeNoChild (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (noChild : ∀ v : Fin 16, Kill.stateWord x.ram v ≠ 0 → Kill.parentWord x.ram v ≠ 1)
    (pid : Kill.pidWord x.ram i = 1) :
    ∃ n, TrapCode D J w e sig (WaitKc C e sig) n x (fun y => ∃ z : View,
      Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x) 0xfffffffffffffff6
        (pushRam S (Direct.HighCert.mask w x)) z ∧ Direct.HighCert.Shadow w z y) := by
  obtain ⟨none,sel⟩ := scanNoChild hw stack proc noChild pid
  obtain ⟨n,code⟩ := codeNone (C := C) (D := D) (J := J) (e := e) (sig := sig) hw safe stack ip sp
    caller low none
  refine ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,?_,sh⟩⟩
  rw [sel] at r
  exact r

theorem codeNoChildP (hw : valid w) (safe : Direct.HighCert.Protects w J) (stack : Stack S)
    (ip : x.pc = 0x201c50) (sp : x.regs[4] = S) (caller : Inside Inputs (x.regs[7] + 0x2b4) 4)
    (low : (memLoad (Direct.HighCert.mask w x).ram S 64).toNat < 2^30)
    (proc : x.regs[7] = Transport.proc KernelLinkMap.pinned i)
    (noChild : ∀ v : Fin 16, Kill.stateWord x.ram v ≠ 0 → Kill.parentWord x.ram v ≠ 1)
    (pid : Kill.pidWord x.ram i = 1) :
    ∃ n, TrapCodeX D J w e sig (WaitKcP C e sig) n x (fun y => ∃ z : View,
      Direct.FamilyWait4.Returned S (Direct.HighCert.mask w x) 0xfffffffffffffff6
        (pushRam S (Direct.HighCert.mask w x)) z ∧ Direct.HighCert.Shadow w z y) := by
  obtain ⟨none,sel⟩ := scanNoChild hw stack proc noChild pid
  obtain ⟨n,code⟩ := codeNoneP (C := C) (D := D) (J := J) (e := e) (sig := sig) hw safe stack ip sp
    caller low none
  refine ⟨n,code.weaken fun y ⟨z,r,sh⟩ => ⟨z,?_,sh⟩⟩
  rw [sel] at r
  exact r

end Kernel.Proofs.Direct.SlotModel.SysTransition
