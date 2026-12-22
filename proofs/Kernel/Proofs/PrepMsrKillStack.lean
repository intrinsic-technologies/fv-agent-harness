import Kernel.Proofs.PrepMsrKillFamily
import Kernel.Proofs.UserCopyRunSlotStack
import Kernel.Proofs.UserFaultCleanupFields

namespace Kernel.Proofs.Direct.SlotModel.Kill
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.Schedule (procTF cell procTF_nat)
open Kernel.Proofs.Direct.UserMap (countAddr count_nat)
open Kernel.Proofs.Direct.UserCopy (Words saved)
open Kernel.Proofs.Direct.SlotModel.FaultDispatch (Cleaned ExitStack)
open Kernel.Proofs.Direct.SlotModel.SysTransition (trapWord OrdinaryAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

abbrev base : Addr := 0x123feb0
theorem stack : ExitStack base := ⟨by decide,by decide⟩

theorem outer : Inside Workspace 0x123fee8 56 :=
  ⟨by decide,by decide,fun _ lo hi => .inr (.inl
    ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩)⟩

def CallerBytes (p : Fin 16) (q : Addr) :=
  Window 0x123fee8 104 q ∨ Window (procTF p).toNat 176 q

structure Saved (p : Fin 16) (x y : View) (m : Ram) : Prop where
  pops : Words 0x123fee8 0x200cae y m
  ret : WordAt m 0x123ff48 0x2070b2
  tf : ∀ j, j < 22 → WordAt m (cell (procTF p) j) (trapWord x.regs j)

variable {x y : View} {p i : Fin 16} {m n : Ram} {j : Nat} {s : TraceStates}
  {w : InitialWorld} {e : PlatformEnv} {b c : PlatformState}

theorem callerRet : Inside (CallerBytes p) 0x123ff48 8 := by
  refine ⟨by decide,by decide,fun _ lo hi => .inl ?_⟩
  exact ⟨Nat.le_trans (by decide) lo,Nat.lt_of_lt_of_le hi (by decide)⟩

theorem callerWord (hj : j < 22) : Inside (CallerBytes p) (cell (procTF p) j) 8 := by
  have bound := Direct.Schedule.procTF_inside p
  have area : Inside (CallerBytes p) (procTF p) 176 :=
    ⟨bound.1,bound.2.1,fun _ lo hi => .inr ⟨lo,hi⟩⟩
  exact area.sub (8*j) 8 (by omega)

theorem Saved.frame (h : Saved p x y m) (fr : Frame (CallerBytes p) m n) : Saved p x y n := by
  refine ⟨UserCopy.Words.frame h.pops outer (fr.mono ?_),h.ret.frame fr callerRet.byte,
    fun j hj => (h.tf j hj).frame fr (callerWord hj).byte⟩
  intro q hp
  exact .inl ⟨hp.1,Nat.lt_of_lt_of_le hp.2 (by decide)⟩

def spill (y : View) : Ram := memStore (saved 0x123fee8 y) 0x123fee0 y.regs[0]

theorem Saved.spill (args : OrdinaryAt s j p x y) : Saved p x y (Kill.spill y) := by
  have target := args.word
  rw [args.sp] at target
  have pops : Words 0x123fee8 0x200cae y (saved 0x123fee8 y) :=
    UserCopy.saved_words outer target
  have past := UserCopy.saved_frame outer y
  have ret : WordAt (saved 0x123fee8 y) 0x123ff48 0x2070b2 := by
    have higher : Inside (fun q => ¬ Window (0x123fee8#64).toNat 48 q) 0x123ff48 8 := by
      refine ⟨by decide,by decide,fun q lo _ hp => ?_⟩
      exact (Nat.not_lt_of_le (Nat.le_trans (by decide) lo)) hp.2
    exact args.ret.frame past higher.byte
  have tf (l : Nat) (hl : l < 22) :
      WordAt (saved 0x123fee8 y) (cell (procTF p) l) (trapWord x.regs l) := by
    have lower : Inside (fun q => ¬ Window (0x123fee8#64).toNat 48 q) (procTF p) 176 := by
      unfold Inside
      rw [procTF_nat]
      refine ⟨by omega,by omega,fun q _ hi hp => ?_⟩
      have := hp.1
      simp only [BitVec.reduceToNat] at this
      omega
    exact (args.words l hl).frame past (lower.sub (8*l) 8 (by omega)).byte
  apply Saved.frame ⟨pops,ret,tf⟩
  unfold Kill.spill
  refine Frame.afterWrite _ _ _ (Frame.refl _) (by decide) ?_
  intro q hp lo hi
  unfold CallerBytes Window at hp
  rw [procTF_nat] at hp
  simp only [BitVec.reduceToNat] at lo hi
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem callerFrame (h : Cleaned w e p i base b c) :
    Frame (CallerBytes p) b.cpu.external c.cpu.external := by
  intro q hq
  rcases hq with onStack | onProc
  · apply h.stack stack
    exact ⟨Nat.le_trans (by decide) onStack.1,Nat.lt_of_lt_of_le onStack.2 (by decide)⟩
  · apply h.table stack
    unfold Window at onProc ⊢
    rw [procTF_nat] at onProc
    rw [count_nat]
    by_cases eq : p.val = i.val <;> constructor <;> omega

end Kernel.Proofs.Direct.SlotModel.Kill
