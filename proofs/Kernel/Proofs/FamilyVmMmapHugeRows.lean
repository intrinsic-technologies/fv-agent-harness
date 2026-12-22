import Kernel.Proofs.FamilyVmMmapHugeBack
import Kernel.Proofs.FamilyVmMmapEarlyRows
import Kernel.Proofs.FamilyVmMmapEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtDispatchEntry IssuedCall Origin)
open Kernel.Proofs.Direct.Assembly.Slice (CheckedTick LaterUser UserResources RowWith StrongCosted
  AnswerStop)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open Kernel.Spec.PageTable (hugeBytes)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {s : Fin 16} {x : View} {v : Addr} {t : TraceStates} {j k n : Nat} {i : Fin 16} {ip : Addr}
  {a : PlatformState}

theorem hugeJ {ec cost : Nat} (o : Origin t j s ip x) (num : regRax (t j).cpu = 19)
    (ar : Arena s x.ram) (len : x.regs[6] ≠ 0) (anon : x.regs[10].setWidth 32 &&& 0x20#32 ≠ 0)
    (entry : ∀ {u y : View}, Started s 19 x u → MmapPro u y →
      Registry.PC.Journal.Cert ec y (MmapHugeAt u))
    (br : ∀ {u y : View}, Started s 19 x u → HugeBack u (bump (hugeBytes s)) y →
      Registry.PC.Journal.Cert cost y (MmapExit u v))
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    JRun s (185 + (26 + (ec + ((3 + 17) + (cost + (8 + 14)))))) x (fun z => ∃ u, Started s 19 x u ∧
      (∀ k, k < 22 → WordAt u.ram (cell (procTF s) k) (SysTransition.trapWord x.regs k)) ∧
      Posted s u v z) := by
  refine (mmapStartJ o num).bind fun u hu => ?_
  obtain ⟨r,words⟩ := hu
  have more := r.extra rfl
  have pc : u.pc = 0x201190 := r.pc
  have pre := Registry.PC.Journal.Checked.Vm.mmapPro pc r.sp r.ret
    (by rw [r.second]; exact len) (by rw [more.1]; exact anon)
  refine (JRun.cert s pre).bind fun y h => ?_
  refine (JRun.cert s (entry r h)).bind fun y1 h1 => ?_
  refine (hugeBackJ h1 r.proc (r.arena ar).layout).bind fun y2 h2 => ?_
  refine (JRun.cert s (br r h2)).bind fun y3 ex => ?_
  refine (JRun.cert s (Registry.PC.Journal.Checked.Vm.mmapEpilogue ex)).bind fun y4 ep => ?_
  obtain ⟨pc4,sp4,v4,bx4,bp4,r12,r13,r14,r15,ram4⟩ := ep
  have ret : Unmap.Returned s u v y4 :=
    ⟨pc4,sp4,v4,bx4,bp4,r12,r13,r14,r15,Unmap.EffectOn.scratch (by rw [ram4]; exact ex.frame)⟩
  exact (JRun.cert s (postJ ret r.dispatch nb)).weaken fun z p => ⟨u,r,words,p⟩

def MmapHighFixed (s : TraceStates) (j : Nat) : Prop :=
  regRsi (s j).cpu ≠ 0 ∧ (s j).cpu.GPR[10].setWidth 32 &&& 0x20#32 ≠ 0 ∧
    fixedOf (s j).cpu.GPR[10] ≠ 0 ∧ regRdi (s j).cpu >>> 33 ≠ 0

def HugeMisaligned (s : TraceStates) (j : Nat) : Prop :=
  MmapHighFixed s j ∧ regRdi (s j).cpu <<< 43 ≠ 0

def HugeAbove (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  MmapHighFixed s j ∧ regRdi (s j).cpu <<< 43 = 0 ∧
    (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (regRdi (s j).cpu).toNat

def HugeTooLong (i : Fin 16) (s : TraceStates) (j : Nat) : Prop :=
  MmapHighFixed s j ∧ regRdi (s j).cpu <<< 43 = 0 ∧
    ¬ (bump (hugeBytes i) + 0x200000000#64).toNat ≤ (regRdi (s j).cpu).toNat ∧
    (bump (hugeBytes i) + 0x200000000#64 - regRdi (s j).cpu).toNat < (regRsi (s j).cpu).toNat

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
