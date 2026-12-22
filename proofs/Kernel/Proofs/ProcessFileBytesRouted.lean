import Kernel.Proofs.ProcessFileBytesPlans
import Kernel.Proofs.ProcessFileBytesRetry
import Kernel.Proofs.ProcessFileBytesSchedule
import Kernel.Proofs.ProcessFilePoolAnswer
import Kernel.Proofs.ProcessOutsideFileTick
import Kernel.Proofs.ProcessOutsideSelected
import Kernel.Proofs.ProcessOutsideRandom

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFileBytes
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (CodeCheck PidStep IssuedCall)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.lazyWhnfCore true

theorem routed {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b : PlatformState} {j n t num : Nat} {i : Fin 16} {ip : Addr}
    (hw : valid w) (call : IssuedCall w e sig b j i n ip)
    (nr : ProcessView.nr (traceWith e sig b) j = num) (small : num < 34)
    (adj : Adjacent (traceWith e sig b) j t) :
    ∃ l, j+1 ≤ l ∧ l ≤ t ∧ Preserves (traceWith e sig b) (j+1) l ∧
      Span e sig (SlotModel.SysTransition.Driver.Framed.Prefix w e sig)
        (j+1) (traceWith e sig b (j+1)) l (traceWith e sig b l) ∧
      ProcessFiles.Routed w e sig b j i ip num l (traceWith e sig b l) := by
  obtain ⟨r,c,path,hi,done⟩ := KeyHandoff.before_user
    (ProcessOutside.route (num := num) call nr small) rfl call.covered
    (fun h => h.1.2.1) adj.order adj.later
  obtain ⟨_,atC,ticks⟩ := path.traced rfl call.covered
  subst c
  have lo := path.fold (fun k _ => j+1 ≤ k) (Nat.le_refl _) fun _ _ _ _ h _ _ => Nat.le.step h
  refine ⟨r,lo,hi,?_,path.map (fun _ _ _ _ _ h => h.1.1),done⟩
  apply Preserves.interval lo
  intro k low high
  have h := ticks k low high
  have pid : PidStep w e sig k (traceWith e sig b k) (traceWith e sig b (k+1)) (obsWith e sig b k) :=
    h.1.1.elim (fun g => .inl g.1.1) (fun f => .inr f.1.1.1)
  exact Preserves.metadata h.2 (ProcessFiles.dispatchPool hw pid.dispatch)

theorem randomRow (resume : ResumeAnswer) : NonWriteRow (fun r => r = 33) := by
  intro w e sig b j i n ip t entry call nr cov adj
  have hw := entry.here.boot.1
  obtain ⟨l,jl,hl,before,_,k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩ :=
    routed (num := 33) hw call nr (by decide) adj
  have inp := SlotModel.RandomRow.entryInputs call entry.src pre hist sel fresh hd mt
  have hm : restricted w (traceWith e sig b l).cpu.external :=
    SlotModel.UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked))
      entry.here.restricted
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.OutsideRandom.Kernel.Proofs.Direct.SlotModel.RandomRow.bodyPaired
      (sig := sig) (l := l) hw call.env b inp sel.root hm
  obtain ⟨r,c,lo,hi,after,path,⟨_,_,⟨⟨res,kc⟩,_⟩⟩,_⟩ :=
    Preserves.callback plan rfl (cov.mono hl) hl adj.later fun hit => by
      have keep := ProcessOutside.Random.frame hw hit.1.1
      exact ⟨keep.1,keep.2.1.mono fun _ hp => .inl (.inl hp),keep.2.2⟩
  have atC := (path.traced rfl (cov.mono hl)).2.1
  subst c
  have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l (traceWith e sig b l)
      r (traceWith e sig b r) :=
    path.map fun _ _ _ _ _ h => .inr (.inr h.2)
  have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
      (SlotModel.RandomRun.UserWrite i) w e sig) l (traceWith e sig b l) r (traceWith e sig b r) :=
    path.map fun _ _ _ _ _ h => (CodeCheck.control h.1.1).1
  have mxB := RunGuardCold.mxcsrSpan path fun h =>
    (CodeCheck.dropRx (CodeCheck.dropSlot h.1.1)).1.2.1.2
  have rp := SlotModel.RandomRow.randomFinish entry.src call pre ent hist sel.ready sel.kernel kp dk
    fresh hd mt body secure mxB res kc
  have value : (view (traceWith e sig b r)).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
    obtain ⟨_,_,_,_,_,_,z,out,rel,_⟩ := res
    have hv : (view (traceWith e sig b r)).regs[0] = z.regs[0] := by rw [rel.regs]
    intro eq
    apply out.active
    rw [← hv,eq]
  have ne : l ≠ r := by
    intro eq
    have first := inp.args.pc
    rw [eq,rp.reply.pc] at first
    contradiction
  have tail := afterReply ProcessFilePool.wideAnswer resume entry call
    (ProcessOutside.widenWrite entry call rp) value (by omega) cov adj hi
  exact ((before.trans after (by omega)) (entryInvariant entry)).2.trans tail hi

end Kernel.Proofs.Direct.ProcessFileBytes
