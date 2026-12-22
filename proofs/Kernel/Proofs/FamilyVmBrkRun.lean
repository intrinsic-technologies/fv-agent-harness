import Kernel.Proofs.FamilyVmBrkEntry
import Kernel.Proofs.FamilyVmWords
import Kernel.Proofs.UserAllocRunBrkReduce

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.UserAlloc (BrkBounds brkCur brkStart brkArea)
open Kernel.Proofs.Direct.ProcessRun (fieldAddr field_nat)
open Kernel.Proofs.Direct.SlotModel.SysTransition (Origin)
open Kernel.Proofs.Direct.Schedule (cell procTF)
open SlotModel.UserAlloc.Brk (grows value allowed oldTop newTop reduceCost)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s : Fin 16} {x u : View} {t : TraceStates} {j : Nat} {ip : Addr}
variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat} {b : PlatformState}

def argView (x : View) : View := {x with regs := x.put 6 x.regs[7]}

theorem brkWords (r : Started s 18 x u) :
    brkStart u.ram s = brkStart x.ram s ∧ brkCur u.ram s = brkCur x.ram s := by
  have p1 := field_nat s (off := 0x2e8) (by decide)
  have p2 := field_nat s (off := 0x2f0) (by decide)
  have sl := s.isLt
  constructor
  · exact r.brkFrame.load ⟨by omega,by omega,fun q lo hi => by unfold brkArea Window; omega⟩
  · exact r.brkFrame.load ⟨by omega,by omega,fun q lo hi => by unfold brkArea Window; omega⟩

theorem growsAt (r : Started s 18 x u) : grows s u ↔ grows s (argView x) := by
  obtain ⟨st,cu⟩ := brkWords r
  have h6 : u.regs[6] = (argView x).regs[6] := by
    rw [r.first]
    simp [argView,View.put]
  unfold grows allowed oldTop newTop
  rw [h6,st,cu]
  rfl

theorem valueLow (bb : BrkBounds x.ram s) : (value s x).toNat ≤ 0x102000000 := by
  unfold value
  split
  · rename_i ok
    exact ok.2
  · exact bb.hi

theorem valueNonblocking (bb : BrkBounds x.ram s) : value s x ≠ KernelObjects.Dispatch.kBlock := by
  have low := valueLow bb
  rw [Ne,addr_eq]
  change ¬ (value s x).toNat = 0x4000000000000000
  omega

theorem handlerWords18 {y : View} (f : SysTransition.Fresh s x y)
    (h : SysTransition.Handler y 18 0x200cae u) :
    ∀ k, k < 22 → WordAt u.ram (cell (procTF s) k) (SysTransition.trapWord x.regs k) := by
  have fr : Frame (fun q => ¬ Window 0x123ff10 8 q) y.ram u.ram := by
    rw [h.mem,SysTransition.pushed,f.spAt]
    refine Frame.afterWrite _ _ _ (.refl _) (by decide) ?_
    intro q hq lo hi
    apply hq
    change 0x123ff10 ≤ q.toNat at lo
    change q.toNat < 0x123ff10 + 8 at hi
    unfold Window
    omega
  intro k hk
  refine (f.words k hk).frame fr fun q hq => ?_
  have pos := cellByte s hk hq
  have sl := s.isLt
  unfold Window
  omega

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
