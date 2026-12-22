import Harness.Proofs.Guarantees.ToolsNonFileFramesPollTarget
import Kernel.Proofs.ProcessPipeCallArgs

namespace Kernel.Proofs.Direct.SlotModel.Borrow.Poll
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeCall (addressKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 550000

variable {w : InitialWorld} {e : PlatformEnv} {s : TraceStates}
  {a c : PlatformState} {i : Fin 16} {j l : Nat} {t ret : Addr}

theorem invalidExact [Kernel.Proofs.NetworkConfig] (hw : valid w) (s : Stage w e a
    (fun z => PollExit i t ret (Direct.HighCert.mask w (view a)) z ∧
      z.ram = (Direct.HighCert.mask w (view a)).ram) l c) :
    StageExact w e a i t ret l c := by
  refine ⟨Stage.mono s (fun _ result => result.1),?_⟩
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,y,⟨z,⟨_,ram⟩,sh⟩,_,stable⟩,_⟩ := s
  intro p hp
  have safe : ¬ w.inPayload 3 p := fun key =>
    (UserRun.fixed_away (i := i) hw (.inr (.inl key))).1 hp.1
  refine (stable p (SlotModel.NanoTime.slot_outside hw i p hp.1).1).trans
    ((sh.mem p safe).trans ?_)
  rw [ram]
  exact ((Direct.HighCert.Shadow.masked w (view a)).mem p safe).symm

def pollBuffer (i : Fin 16) (a : PlatformState) :=
  ProcessView.Buffer a i (view a).regs[6].toNat (8 * min (view a).regs[2].toNat 32)

structure Attempt (i : Fin 16) (a c : PlatformState) : Prop where
  tree : UserState.Tree a.cpu.external i
  tables : Frame (c6iMetalLayout.slotTables i).contains a.cpu.external c.cpu.external
  outside : Frame (fun p => (c6iMetalLayout.slotRange i).contains p ∧
    ¬ pollBuffer i a p) a.cpu.external c.cpu.external

theorem attempt [Kernel.Proofs.NetworkConfig] (hw : valid w) (stack : Stack t)
    (tree : UserState.Tree a.cpu.external i)
    (buf : (view a).regs[6] = buffer (Direct.HighCert.mask w (view a)))
    (cnt : (view a).regs[2] = count (Direct.HighCert.mask w (view a)))
    (done : StageExact w e a i t ret l c) : Attempt i a c := by
  obtain ⟨⟨_,_,_,⟨_,_,_,_,_,_,y,⟨z,exit,sh⟩,_,stable⟩,_⟩,outside⟩ := done
  have keep := pollActual (a := a) (c := c) hw exit sh stable
  refine ⟨tree,keep.mono fun _ hp => retryPollKept_boot stack (UserState.PageReads.slot hp).1,?_⟩
  have pages : Frame (SlotInit.pages i) a.cpu.external (Direct.HighCert.mask w (view a)).ram :=
    (Direct.HighCert.mask_frame w (view a)).mono fun _ hq => low_unmasked hw (slot_pages_low _ hq)
  rintro p ⟨slot,miss⟩
  refine outside p ⟨slot,?_⟩
  rintro _ ⟨d,lt,hit⟩
  apply miss
  unfold pollBuffer
  rw [buf,cnt]
  exact ⟨d,lt,(HighCert.address_pages tree pages).mp hit⟩

abbrev AtIssue (s : TraceStates) (j : Nat) (i : Fin 16) (c : PlatformState) :=
  ProcessView.Frame i (s j) c (ProcessView.output (s j) i)

theorem issueStart (s : TraceStates) (j : Nat) (i : Fin 16) : AtIssue s j i (s j) :=
  ⟨fun _ _ => rfl,fun _ _ _ => Iff.rfl,fun _ _ _ => rfl⟩

theorem issueReads (old : AtIssue s j i a) (tree : UserState.Tree (s j).cpu.external i)
    (reads : Frame (UserState.Reads i) a.cpu.external c.cpu.external) :
    AtIssue s j i c := by
  have tables : Frame (c6iMetalLayout.slotTables i).contains (s j).cpu.external c.cpu.external :=
    Frame.trans old.tables (UserState.slot_frame reads)
  exact ⟨tables,fun _ _ _ => addressKeep tree tables,
    fun p hp miss => (reads p (.inl hp)).trans (old.bytes p hp miss)⟩

theorem Attempt.extend (step : Attempt i a c) (args : ProcessPipeCall.Arguments s j (view a))
    (number : ProcessView.nr s j = 30) (old : AtIssue s j i a) : AtIssue s j i c := by
  refine ⟨fun p hp => (step.tables p hp).trans (old.tables p hp),
    fun v wr p => (old.mappings v wr p).trans (addressKeep step.tree step.tables),?_⟩
  intro p hp miss
  refine Eq.trans (step.outside p ⟨hp,?_⟩) (old.bytes p hp miss)
  unfold pollBuffer
  rw [args.fd,args.ptr]
  rintro ⟨d,lt,hit⟩
  apply miss
  unfold ProcessView.nr at number
  simp only [ProcessView.output,number]
  exact ⟨d,lt,(old.mappings _ _ _).mpr hit⟩

end Kernel.Proofs.Direct.SlotModel.Borrow.Poll
