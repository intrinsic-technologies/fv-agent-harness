import Kernel.Proofs.ProcessSwitchServiceNetRandomBody

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.RandomRow
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.Direct.Assembly Kernel.Proofs.Direct.Assembly.Slice
open Kernel.Proofs.Direct.NetRun.DenialVisit
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall CodeCheck)
open ProcessSwitch.ServiceNet (prefixSlot address)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 920000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {ip p : Addr} {j n : Nat}

theorem randomBeforeChange (entry : PhysicalEntry VisitInvariant w e sig b j 0)
    (call : IssuedCall w e sig b j 0 n ip) (nr : regRax (traceWith e sig b j).cpu = 33)
    (reg : (c6iMetalLayout.slotRange 0).contains p)
    (out : ¬ ProcessView.Buffer (traceWith e sig b j) 0
      (regRdi (traceWith e sig b j).cpu).toNat
      (min (regRsi (traceWith e sig b j).cpu).toNat 4096) p) :
    ∃ m, Resume.PlanCost e sig (fun _ u v _ => peek v.cpu.external p = peek u.cpu.external p)
      m (j+1) (traceWith e sig b (j+1)) (AnswerStop w e sig b j 0) := by
  let keep : Check := fun _ u v _ => peek v.cpu.external p = peek u.cpu.external p
  have hw : valid w := entry.here.boot.1
  have he := call.env
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨c0,plan1⟩ := entryPlan call nr
  have mem0 : restricted w (traceWith e sig b (j+1)).cpu.external :=
    (boot_restricted entry.here.boot).frame (entry.here.intact.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨m,plan⟩ := RunGuardCold.Cost.bindVariable (plan1.history.map (Q := keep)
      fun _ _ _ _ _ s => prefixSlot hw s 0 p reg)
    (S := AnswerStop w e sig b j 0) (by
    rintro l c ⟨_,_,k,a,pre,lo0,ent,hist,lo,sel,kp,dk,x,⟨y,fresh,hd⟩,mt⟩
    have hd33 : SysTransition.Handler y 33 0x200cae x := by
      rw [nr] at hd
      exact hd
    have inp := entryInputs call entry.src pre hist sel fresh hd33 mt
    have hm : restricted w c.cpu.external :=
      UserAlloc.Vm.restrictedSpan (model := b)
        ((pre.map fun _ _ _ _ _ s => ⟨s.tick b,KeyHandoff.GuardCheck.pid s⟩).trans
          (hist.map fun _ _ _ _ _ s => (RunGuardCold.Altered.Step.ofHistory s).checked)) mem0
    have pages := (ent.frame.mono (Q := BootPT.area) fun _ h => Direct.Inputs.tables h).trans
      (SysTransition.RequestStep.tables (hist.map fun _ _ _ _ _ h => h.request))
    have off : ∀ d, d < Direct.RandomRun.capped (view c).regs[2] →
        ¬ userByteAddress c.cpu.external 0 ((view c).regs[6].toNat+d) true p := by
      intro d hd hit
      have args := RandomRun.entered fresh.toCaller fresh.spAt hd33
      obtain ⟨_,dst,len,_⟩ := fresh.user _ ent.origin.regs
      rw [mt.regs,args.dst,dst] at hit
      rw [mt.regs,args.len,len] at hd
      exact out ⟨d,hd,address inp.tree pages hit⟩
    obtain ⟨nb,raw⟩ := randomBody (sig := sig) (j := l) hw he inp reg off
    have root := SysTransition.costCarry
      (X := fun _ u _ _ => u.cpu.CR3 = c6iMetalLayout.slotPml4 0)
      (H := fun _ u => u.cpu.CR3 = c6iMetalLayout.slotPml4 0) raw sel.root
      (fun _ h rt => ⟨rt,(CodeCheck.control h.1).1.kept.root.trans rt⟩)
    have paired := SysTransition.PipeEffects.pairedPlan (J := RandomRun.UserWrite 0) b
      (root.map (Q := fun t u v obs => RootTick 0 w e sig t u v obs ∧ keep t u v obs)
        fun _ _ _ _ _ s => ⟨⟨s.1.1,s.2⟩,s.1.2⟩)
      (fun hit => hit.1.1.widen hit.1.2) hm hw userWrite_dma (userWrite_nic hw)
    refine ⟨nb+14,(paired.history.map (Q := keep) fun _ _ _ _ _ h => h.1.2).bind (m := 14) ?_⟩
    rintro l2 c2 ⟨spanP,le,⟨⟨spanR,_,⟨⟨res,kc2⟩,_⟩⟩,_⟩⟩
    have body : Span e sig (RunGuardCold.Fresh.Tick w e sig b) l c l2 c2 :=
      spanP.map fun _ _ _ _ _ h => .inr (.inr h.2)
    have secure : Span e sig (SlotModel.HighCert.TrapSecure (fun _ => False)
        (RandomRun.UserWrite 0) w e sig) l c l2 c2 :=
      spanP.map fun _ _ _ _ _ h => (CodeCheck.control h.1.1.1).1
    have mxB : FxState.ValidMXCSR c.cpu.MXCSR → FxState.ValidMXCSR c2.cpu.MXCSR :=
      RunGuardCold.mxcsrSpan spanR fun h => (CodeCheck.check (h.1.1.widen h.1.2)).1.2
    have rp := randomFinish entry.src call pre ent hist sel.ready sel.kernel kp dk fresh hd33 mt
      body secure mxB res kc2
    have value : (view c2).regs[0] ≠ KernelObjects.Dispatch.kBlock := by
      obtain ⟨_,_,_,_,_,_,z,result,rel,_⟩ := res
      have hv : (view c2).regs[0] = z.regs[0] := by rw [rel.regs]
      intro eq
      apply result.active
      rw [← hv,eq]
    have long : j+1+(c0+183) ≤ l2 := by omega
    refine ((Replied.answerFramed he entry.here entry.src chk call rp long value).map
      (Q := keep) fun _ _ _ _ _ s => prefixSlot hw (.inr s) 0 p reg).weaken ?_
    rintro _ _ ⟨pk,ures,_⟩
    exact ⟨_,pk.ready (by omega) ures⟩)
  exact ⟨_,plan⟩

end Kernel.Proofs.Direct.SlotModel.RandomRow
