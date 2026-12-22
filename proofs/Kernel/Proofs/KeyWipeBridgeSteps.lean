import Kernel.Proofs.KeyColdJournal
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.KeyWipePairRet
import Kernel.Proofs.UserStateCore

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.KeyHandoff
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Spec.PageTable (privatePage)
open scoped X86.Runtime.Syntax X86.Machine.Hardware

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 360000

variable {w w' : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {online : Bool}
variable {a b b' c d x y z : PlatformState} {i j j' k m n : Nat} {o r : StepObs}

theorem Clean.wipeStep (h : WipeCheck w e sig i a c o) : Clean e sig i a c o :=
  fun ordinary p v hit _ => h.scrub ordinary p v hit

omit [Kernel.Proofs.NetworkConfig] in
theorem scrubPc_skip (ip : a.cpu.RIP = scrubPc n) (small : n < 5) : Registry.PC.skip a := by
  unfold Registry.PC.skip
  rw [ip]
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> decide

theorem ScrubWait.wipeProtected (h : ScrubWait w e sig i a j c) (no : Registry.PC.skip a) :
    Span e sig (Registry.PC.protect (WipeCheck w e sig)) i a j c := by
  induction h with
  | start => exact .zero _ _
  | pause prev pre trip ih =>
    refine ih.trans (Registry.PC.detour trip.trip ?_ (.inl (.enter pre trip)) (.inl (.leave trip))).span
    unfold Registry.PC.skip
    exact fun eq => no (prev.resumeView.pc.symm.trans eq)

theorem ScrubRun.wipeProtected (h : ScrubRun w e sig i a n j c) :
    Span e sig (Registry.PC.protect (WipeCheck w e sig)) i a j c := by
  induction h with
  | start => exact .zero _ _
  | snoc prev wait store ih =>
    obtain ⟨_,issue,_⟩ := store.actual
    exact .snoc (ih.trans (wait.wipeProtected (scrubPc_skip prev.pc issue.slot))) store.edge
      ⟨.inl (.store store),scrubPc_skip store.pc issue.slot⟩

theorem WipeReturned.protectedSteps (h : WipeReturned w e sig i a j c) :
    Span e sig (Registry.PC.protect (WipeCheck w e sig)) i a j c := by
  obtain ⟨_,_,_,_,_,rfl,post,wait,wit⟩ := h.steps
  refine .snoc (post.steps.wipeProtected.trans (wait.wipeProtected ?_)) wit.edge ⟨.inr wit,?_⟩
  · unfold Registry.PC.skip
    rw [post.pc]
    decide
  · unfold Registry.PC.skip
    rw [wit.ip]
    decide

structure WipeCpu (s t : RamState) : Prop where
  system : UserState.System s → UserState.System t
  root : t.CR3 = s.CR3
  ds : t.DS = s.DS
  es : t.ES = s.ES
  fs : t.FS = s.FS
  gs : t.GS = s.GS
  debugctl : t.IA32_DEBUGCTL = s.IA32_DEBUGCTL

variable {s t u : RamState}

omit [Kernel.Proofs.NetworkConfig] in
theorem WipeCpu.refl (s : RamState) : WipeCpu s s := ⟨id,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem WipeCpu.trans (h : WipeCpu s t) (g : WipeCpu t u) : WipeCpu s u :=
  ⟨g.system ∘ h.system, g.root.trans h.root, g.ds.trans h.ds, g.es.trans h.es,
    g.fs.trans h.fs, g.gs.trans h.gs, g.debugctl.trans h.debugctl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem WipeCpu.raise (a : PlatformState) (signal : Option AsyncSignal) :
    WipeCpu a.cpu (raiseSignal signal a).cpu := by
  rcases signal with _ | (_ | _) <;>
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem WipeCpu.fixed (eq : fixedPart t = fixedPart s) : WipeCpu s t :=
  ⟨fun sys => sys.transfer ⟨⟨congrArg (·.CR0) eq,congrArg (·.CR3) eq,congrArg (·.CR4) eq,
    congrArg (·.XCR0) eq,congrArg (·.IA32_EFER) eq,congrArg (·.IA32_STAR) eq,
    congrArg (·.IA32_LSTAR) eq,congrArg (·.IA32_FMASK) eq,congrArg (·.GDTR) eq,
    congrArg (·.IDTR) eq,congrArg (·.TR) eq,congrArg (·.LDTR) eq,congrArg (·.DR7) eq⟩,
    congrArg (·.IA32_PAT) eq,congrArg (·.IA32_MTRR_DEF_TYPE) eq,congrArg (·.MTRR_Fixed) eq,
    congrArg (·.MTRR_Base) eq,congrArg (·.MTRR_Mask) eq,congrArg (·.FXSAVE_MXCSR_Mask) eq⟩,
   congrArg (·.CR3) eq,congrArg (·.DS) eq,congrArg (·.ES) eq,
   congrArg (·.FS) eq,congrArg (·.GS) eq,congrArg (·.IA32_DEBUGCTL) eq⟩

theorem WipeCpu.quiet (h : NicExec.Quiet w e sig i a c o) : WipeCpu a.cpu c.cpu := by
  refine (WipeCpu.raise a (sig i)).trans ?_
  cases h with
  | issue _ wit =>
    obtain ⟨_,issue,svc⟩ := wit.service
    exact .fixed (issue.fixed svc)
  | enter _ trip =>
    rw [trip.enter.cpu]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | leave trip =>
    rw [trip.leave.cpu]
    exact ⟨fun sys => sys.transfer ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem WipeCheck.cpu (h : WipeCheck w e sig i a c o) :
    a.cpu.CPL = 0 ∧ WipeCpu a.cpu c.cpu := by
  have fromQuiet : NicExec.Quiet w e sig i a c o → a.cpu.CPL = 0 ∧ WipeCpu a.cpu c.cpu :=
    fun step => ⟨step.ring,.quiet step⟩
  rcases h with check | ret
  · cases check with
    | store step =>
      obtain ⟨_,issue,svc⟩ := step.actual
      exact ⟨step.before.cpu.core.priv,(WipeCpu.raise a (sig i)).trans (.fixed (issue.fixed svc))⟩
    | enter ready trip => exact fromQuiet (.enter ready trip)
    | leave trip => exact fromQuiet (.leave trip)
  · exact fromQuiet (.issue ip208c85 ret)

end Kernel.Proofs.Direct.KeyHandoff
