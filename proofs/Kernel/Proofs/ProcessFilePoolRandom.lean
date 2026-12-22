import Kernel.Proofs.ProcessFilePoolRouted
import Kernel.Proofs.ProcessOutsideRandom

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFilePool
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (CodeCheck)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
set_option pp.structureInstances false

theorem randomRow (schedule : AnswerSchedule) : Row (fun r => r = 33) := by
  unfold Row
  dsimp only
  intro w e sig b j i n ip t entry call nr cov part _ fd o inode held
  obtain ⟨l,jl,hl,before,_,k,a,pre,ent,hist,sel,kp,dk,x,y,fresh,hd,mt⟩ :=
    routed (num := 33) call nr (by decide) part
  have hw := entry.here.boot.1
  have inp := SlotModel.RandomRow.entryInputs call entry.src pre hist sel fresh hd mt
  have hm : restricted w (traceWith e sig b l).cpu.external :=
    SlotModel.UserAlloc.Vm.restrictedSpan (model := b)
      ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
        (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked))
      entry.here.restricted
  obtain ⟨_,plan⟩ :=
    Kernel.Proofs.OutsideRandom.Kernel.Proofs.Direct.SlotModel.RandomRow.bodyPaired
      (sig := sig) (l := l) hw call.env b inp sel.root hm
  obtain ⟨r,c,lo,hi,path,atC,⟨_,_,⟨⟨res,kc⟩,_⟩⟩,_⟩ :=
    ProcessSwitch.byUser plan (fun hit => (ProcessOutside.Random.frame hw hit.1.1).1)
      rfl (cov.mono hl) hl part.user
  subst c
  have after : Keeps (traceWith e sig b) l r := by
    obtain ⟨_,_,ticks⟩ := path.traced rfl (cov.mono hl)
    exact keepsOfFrames fun q low high =>
      (ProcessOutside.Random.frame hw (ticks q low high).1.1).2.1.mono fun _ hp =>
        .inl (tableBytes hp)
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
  have reply : Keeps (traceWith e sig b) r t := nonblocking schedule entry call (ProcessOutside.widenWrite entry call rp)
    value (by omega) hi cov part
  exact before.trans (Keeps.trans after reply (by omega)) jl held

end Kernel.Proofs.Direct.ProcessFilePool
