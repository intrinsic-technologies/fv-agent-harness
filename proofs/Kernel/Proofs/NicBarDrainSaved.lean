import Kernel.Proofs.NicBarHeaderPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Proofs.Checked.Ena Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

def word (x : PlatformState) : BitVec 32 := memLoad x.cpu.external 0x123ffa4 32

def Seen (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (start h i : Nat) : Prop :=
  ∃ u c p, u < c ∧ c < i ∧ LinkThrough (traceWith e sig b) (obsWith e sig b) start u p h ∧
    Consumed (traceWith e sig b) c p

structure Saved (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (start h : Nat) (up : Bool) (i : Nat) (x : PlatformState) : Prop where
  actual : traceWith e sig b i = x
  covered : CoveredPrefix e sig b i
  history : EventHistory (traceWith e sig b) (obsWith e sig b) start i
  state : EventState h up x
  bit : word x = 0 ∨ word x = 1
  phase : up = decide (word x = 1)
  seen : word x = 1 → Seen e sig b start h i

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start h i j : Nat} {up : Bool} {pc more : Addr} {op : UInt8}

omit [Kernel.Proofs.NetworkConfig] in
theorem word_frame (hw : valid w) (fr : Frame (Resume.StableByte w) x.cpu.external y.cpu.external) :
    word y = word x := by
  have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
  exact fr.load (n := 32) (hit.mono fun _ => Inputs.stable hw)

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.zero (actual : traceWith e sig b i = x) (covered : CoveredPrefix e sig b i)
    (history : EventHistory (traceWith e sig b) (obsWith e sig b) start i)
    (state : EventState 0 false x) (zero : word x = 0) : Saved e sig b start 0 false i x := by
  refine ⟨actual,covered,history,state,.inl zero,?_,?_⟩
  · rw [zero]
    decide
  · intro one
    exact False.elim ((by decide : (0#32) ≠ 1) (zero.symm.trans one))

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.keep (a : Saved e sig b start h up i x)
    (run : ControlRun h up e sig i x j y) (same : word y = word x) :
    Saved e sig b start h up j y := by
  obtain ⟨cov,actual,_⟩ := run.path.traced a.actual a.covered
  have le := run.path.fold (fun n _ => i ≤ n) (Nat.le_refl _)
    (fun _ _ _ _ prev _ _ => Nat.le_succ_of_le prev)
  refine ⟨actual,cov,a.history.extend run.trace a.actual a.covered,run.state,
    by rw [same]; exact a.bit,by rw [same]; exact a.phase,?_⟩
  intro one
  obtain ⟨u,c,p,lo,hi,link,store⟩ := a.seen (same.symm.trans one)
  exact ⟨u,c,p,lo,Nat.lt_of_lt_of_le hi le,link,store⟩

theorem Saved.quiet (a : Saved e sig b start h up i x) (run : GroupSpan w e sig i x j y) :
    Saved e sig b start h up j y :=
  a.keep (a.state.throughQuiet run.path).1 (word_frame run.ready.cpu.world run.frame)

omit [Kernel.Proofs.NetworkConfig] in
theorem Saved.other (a : Saved e sig b start h up i x) (used : h < x.nic.dev.ctrl.produced)
    (ne : ramReadU16 x.cpu.external (eventDst h) ≠ 0) :
    Saved e sig b start (h+1) up i x := by
  refine ⟨a.actual,a.covered,a.history,a.state.nonlink used ne,a.bit,a.phase,?_⟩
  intro one
  obtain ⟨u,c,p,lo,hi,link,store⟩ := a.seen one
  have room := Nat.le_trans a.state.ring.paid a.state.ring.room
  exact ⟨u,c,p,lo,hi,link.nonlink a.history (by rw [a.actual]; exact used)
    (by rw [a.actual]; exact room) (by rw [a.actual]; exact ne),store⟩

theorem Saved.payload (a : Saved e sig b start h up i x)
    (pass : PayloadPass w e sig pc more op h up i x j y) :
    Saved e sig b start (h+1) (decide (word y = 1)) j y := by
  obtain ⟨cov,actual,_⟩ := pass.control.path.traced a.actual a.covered
  refine ⟨actual,cov,a.history.extend pass.control.trace a.actual a.covered,pass.state,
    pass.word,rfl,?_⟩
  intro one
  obtain ⟨u,c,lo,_,hi,link,store⟩ := pass.source a.actual a.covered a.history one
  exact ⟨u,c,h,lo,hi,link,store⟩

end Kernel.Proofs.Direct.NicBar.Drain
