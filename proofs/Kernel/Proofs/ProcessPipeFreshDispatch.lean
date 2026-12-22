import Kernel.Proofs.VisitClockCallEntry
import Kernel.Proofs.ProcessPipeFreshQuiet
import Kernel.Proofs.VisitWriteFresh
import Kernel.Proofs.VisitReadFreshLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessPipeCall
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.ProcessView hiding Frame
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits Widen Leaf)
open SlotModel.SysTransition (PidStep IssuedCall AtDispatchEntry)
open RunGuardCold.Fresh (Tick HistKept kept_files FreshKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b h : PlatformState} {k j l n u : Nat} {ip : Addr} {i : Slot} {p : Rings.Pipe}
  {wr : Bool} {x y : View}

def DispatchRoute (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Slot) (ip : Addr) (u : Nat) (h : PlatformState) : Prop :=
  let s := Checked.Execution.traceWith e sig b
  ∃ k a, Span e sig (PidStep w e sig) (j+1) (s (j+1)) k a ∧
    AtDispatchEntry w e sig b j i ip k a ∧
    Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a u h ∧
    SlotModel.Ready w e h ∧ SlotModel.KernelState h ∧
    SlotModel.Kept a h ∧ SlotModel.DataKept a h ∧
    ∃ x y, SlotModel.SysTransition.Fresh i (view a) y ∧
      SlotModel.SysTransition.Handler y (regRax (s j).cpu).toNat 0x200cae x ∧ Matches x (view h)

theorem freshNumber (sim : Refinement.Match e sig b)
    (call : IssuedCall w e sig b j i n ip)
    (issue : ScalarIssue (traceWith e sig b) k i j p wr) :
    (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar wr := by
  have num := issue.number
  unfold nr at num
  rw [sim.state ((sim.covered.mpr call.covered).mono (Nat.le_succ _))] at num
  exact num

theorem freshDispatch (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b l)
    (call : IssuedCall w e sig b j i n ip) (lt : j < l)
    (num : (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat = scalar wr) :
    let s := traceWith e sig b
    (∃ u, j < u ∧ u ≤ l ∧ FreshQuiet s j u ∧ DispatchRoute w e sig b j i ip u (s u)) ∨
      (s l).cpu.CPL ≠ 3 ∧ FreshQuiet s j l := by
  have start := freshIssueQuiet sim call
  have first := sim.state (sim.covered.mpr call.covered)
  obtain ⟨cost,_,plan⟩ := call.entryDriverChecked
  have prelude := plan.map (Q := PidStep w e sig) fun _ _ _ _ _ step => .inl step.1.1
  rcases freshUntil sim cov lt first prelude (fun s => s.dispatch.priv.1) with
    ⟨d,lo,hi,pre,ent⟩ | ⟨pending,pre⟩
  · have front := start.trans (FreshQuiet.span sim (cov.mono hi) first pre (fun s => s.files))
    have route : SlotModel.SysTransition.Driver.Framed.Safe.Proof 183 (view (traceWith e sig b d))
        (fun v => ∃ y, SlotModel.SysTransition.Fresh i (view (traceWith e sig b d)) y ∧
          SlotModel.SysTransition.Handler y
            (regRax (Checked.Execution.traceWith e sig b j).cpu).toNat 0x200cae v) := by
      cases wr
      · exact RunGuardCold.Fresh.VisitRead.routedRead ent.origin (BitVec.eq_of_toNat_eq num)
      exact RunGuardCold.Fresh.VisitWrite.routedWrite ent.origin (BitVec.eq_of_toNat_eq num)
    have path := Registry.PC.Avoid.followOther (sig := sig) (i := d)
      (Widen.input SlotModel.SysTransition.History.protectedInput)
      (SlotModel.kernelHandler call.env) ent.selected.ready ent.selected.kernel
      (SlotModel.FsRun.FamilyFiles.fileLeaf route) (.refl _)
    have drive := path.map (Q := Registry.PC.Avoid.Step HistKept w e sig)
      fun _ _ _ _ _ hit => Leaf.original hit
    rcases freshUntil sim cov hi rfl drive (fun s => s.1.kernel.priv.1) with
      ⟨u,du,ul,hist,rd,kc,kp,dk,_,x,⟨y,fresh,hd⟩,mt⟩ | ⟨pending,hist⟩
    · have quiet := FreshQuiet.span sim (cov.mono ul) rfl hist
        (fun s => s.1.frame.mono kept_files)
      exact .inl ⟨u,by omega,ul,front.trans quiet,d,_,pre,ent,hist,rd,kc,kp,dk,x,y,fresh,hd,mt⟩
    exact .inr ⟨pending,front.trans (FreshQuiet.span sim cov rfl hist
      (fun s => s.1.frame.mono kept_files))⟩
  exact .inr ⟨pending,start.trans (FreshQuiet.span sim cov first pre (fun s => s.files))⟩

theorem DispatchRoute.ticks
    (route : DispatchRoute w e sig b j i ip u h) :
    Span e sig (Tick w e sig b) (j+1) (Checked.Execution.traceWith e sig b (j+1)) u h := by
  obtain ⟨_,_,pre,_,hist,_⟩ := route
  exact (pre.map (Q := Tick w e sig b) fun _ _ _ _ _ step => .inl step).trans
    (hist.map fun _ _ _ _ _ step => .inr (.inl step))

theorem DispatchRoute.reads
    (route : DispatchRoute w e sig b j i ip u h)
    (entry : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip) (v : Slot) :
    Frame (UserState.Reads v) (Checked.Execution.traceWith e sig b j).cpu.external
      h.cpu.external := by
  obtain ⟨_,a,pre,ent,hist,_,_,_,_,_,_,fresh,hd,mt⟩ := route
  have hw := entry.here.boot.1
  have keep : Frame (FreshKeep i) a.cpu.external h.cpu.external :=
    (RunGuardCold.Fresh.toEntry fresh hd mt).mono fun _ hp => ⟨hp.1,hp.2.1⟩
  have steps := hist.map (Q := SlotModel.KernelChecked w e sig) fun _ _ _ _ _ s => s.1.kernel
  refine Frame.trans ?_ (SlotModel.ProcessRun.fork_low_reads call.env hw steps
    (FreshKeep.tables keep) v)
  rintro q (slot | page | desc)
  · have slots := pre.fold (fun _ d => Frame (Kernel.Spec.Layout.c6iMetalLayout.slotRange v).contains
        (Checked.Execution.traceWith e sig b j).cpu.external d.cpu.external)
      (by
        rw [call.call.result]
        exact SlotModel.SysTransition.callSlot hw entry.src.user.cpu.conditions.precise e
          (sig j) n ip v)
      (by
        intro _ _ _ _ prev _ step
        rcases step.dispatch with db | op
        · exact prev.trans (SlotModel.ProcessRun.debug_slots db v)
        exact prev.trans ((SlotModel.ClockRow.checkedOutside op).mono
          (SlotModel.NanoTime.slot_outside hw v)))
    exact slots q slot
  · exact ent.frame q (Inputs.tables page.1)
  have after := pre.fold (fun _ z => UserRun.TableFrame b z) (call.callerTables entry.src.user)
    (fun _ _ _ _ prev _ step => prev.trans step.dispatch.descriptors)
  exact (after.fields q desc).trans (entry.src.user.system.tables.fields q desc).symm

end Kernel.Proofs.Direct.ProcessPipeCall
