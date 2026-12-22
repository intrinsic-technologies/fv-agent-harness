import Kernel.Proofs.NicBarLinkSample
import Kernel.Proofs.NicBarLinkHistory
import Kernel.Proofs.EgressRunMacSpan
import Kernel.Proofs.DmaRunJump

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.LinkDrain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
open NicExec (FlagStep FlagResult FlagWitness publishSite)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {start d q i j t l : Nat} {r : Regs}

theorem publishPC (he : EnvValid c6iMetalLayout e) (h : Live.Ready w e b)
    (ip : b.cpu.RIP = 0x209407) :
    Resume.PlanCost e sig (PC.protect (FlagStep w e sig 0x209407 1)) 1 i b
      (FlagResult w e sig 0x209407 0x209411 1 i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ Span e sig (Interruption w e sig) i b k a ∧
      Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ blocked
    let u := raiseSignal (sig k) a
    have hx := ha.raise (sig k)
    have clear : ¬ Resume.Pending u := fun p => blocked ⟨p,hx.cpu.free,hx.cpu.run.movss⟩
    have pc : a.cpu.RIP = 0x209407 := mt.pc.trans ip
    have raised : u.cpu.RIP = 0x209407 := (congrArg View.pc (view_raise (sig k) a)).trans pc
    obtain ⟨s,issue⟩ := publishSite.issue hx clear raised
    have svc := issue.service hx
    have wr : FlagWitness w e sig 0x209407 1 k a (complete e u s).1 (complete e u s).2 :=
      ⟨ha,publishSite,pc,clear,s,issue,svc⟩
    have ev : (complete e u s).1.cpu.Current_Event = u.cpu.Current_Event :=
      congrArg (·.Current_Event) (issue.fixed svc)
    have rip : (complete e u s).1.cpu.RIP = a.cpu.RIP + 10 := wr.result.pc
    exact ⟨_,_,wr.edge,⟨.inr wr,by unfold PC.skip; rw [pc]; decide⟩,
      ⟨wr.ready,by rw [rip,pc]; decide,wr.result.regs.trans mt.regs,
        wr.result.flags.trans mt.flags,wr.flag,(stable.storeBoth 0x62a9d8 1#32).trans wr.stable,
        k,a,_,rfl,path,mt,stable,wr.edge,wr⟩,fun pending => ev.symm.trans pending⟩
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ go
    have pc : a.cpu.RIP = 0x209407 := mt.pc.trans ip
    obtain ⟨d,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (pc.symm ▸ publishSite.text) ha.precise ha.dma ha.bar go
    have det := PC.detour (P := Interruption w e sig) trip.trip
      (by unfold PC.skip; rw [pc]; decide) (.enter ha trip) (.leave trip)
    exact ⟨_,c,det.map (fun _ _ _ _ _ irq => ⟨.inl irq.1,irq.2⟩),
      ⟨ha.resume trip,path.trans (det.span.map fun _ _ _ _ _ irq => irq.1),
        mt.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,trip.consumes⟩

structure Online (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (i : Nat) (x : PlatformState) (j : Nat) (y : PlatformState) : Prop where
  out : FlagResult w e sig 0x209407 0x209411 1 i x j y
  fields : StringStep x y
  path : Span e sig (PC.protect (FlagStep w e sig 0x209407 1)) i x j y
  init : RunService.Initialized e sig b j y
  status : Console.OnlineStatus (traceWith e sig b) (obsWith e sig b) j true
  mac : EgressRun.Adopted w e sig b j
  steps : ∀ k, i ≤ k → k < j → MacLog.Checks w e sig b k ∧
    ∀ covered, Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w (traceWith e sig b)
      (obsWith e sig b) k covered

private theorem authority (pre : EgressRun.BeforeTx e sig b i x) (hb : Booted pin w e b)
    (path : Span e sig (PC.protect (FlagStep w e sig 0x209407 1)) i x j y) :
    ∀ k, i ≤ k → k < j → ∀ covered, Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w
      (traceWith e sig b) (obsWith e sig b) k covered := by
  refine (path.fold (fun m a => EgressRun.BeforeTx e sig b m a ∧
    ∀ k, i ≤ k → k < m → ∀ covered, Kernel.Proofs.Checked.Tx.authority KernelLinkMap.pinned pin w
      (traceWith e sig b) (obsWith e sig b) k covered)
    ⟨pre,by intros; omega⟩ ?_).2
  rintro m a c o ⟨tx,prev⟩ edge step
  exact ⟨(tx.edge hb edge step.1.noTx).2,fun k lo hi =>
    (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (prev k lo)
      (fun eq => eq.symm ▸ tx.authority hb edge step.1.noTx)⟩

theorem Sampled.publish (out : Sampled e sig b start d q t l i x)
    (hb : Booted pin w e b) (ready : Live.Ready w e x) (ip : x.cpu.RIP = 0x209407)
    (mac : EgressRun.Adopted w e sig b i) (zero : FlagZero (traceWith e sig b) i) :
    Resume.PlanCost e sig (PC.protect (Assembly.Tick w e sig b)) 1 i x
      (Online w e sig b i x) := by
  have pre := out.prior.span hb (out.path.map (by
    intro _ _ _ _ _ step
    unfold EgressRun.QuietTx Tx.txDoorbellWrites
    rw [step.2]; rfl))
  apply ((publishPC (sig := sig) (i := i) hb.2.1 ready ip).history.map
    (Q := PC.protect (Assembly.Tick w e sig b)) (fun _ _ _ _ _ s => ⟨.nicFlag s.1,s.2⟩)).weaken
  rintro j y ⟨path,_,pub⟩
  obtain ⟨init,status⟩ := out.online hb ready zero pub
  obtain ⟨post,checks⟩ := mac.through hb.1 pre.cover pre.state path (fun s => .flag s.1)
  exact ⟨pub,StringStep.through path (fun _ _ _ _ s => .flag s.1),path,init,status,post,
    fun k lo hi => ⟨checks k lo hi,authority pre hb path k lo hi⟩⟩

theorem Online.caller (out : Online w e sig b i x j y) (sp : x.cpu.GPR[4] = 0x123fe90)
    (saved : NicExec.Saved r x.cpu.external)
    (bound : (memLoad x.cpu.external 0x62a9e0 16).toNat ≤ 11) :
    y.cpu.GPR[4] = 0x123fe90 ∧ NicExec.Saved r y.cpu.external ∧
    (memLoad y.cpu.external 0x62a9e0 16).toNat ≤ 11 :=
  DmaRun.published_inputs out.out sp saved bound

end Kernel.Proofs.Direct.NicBar.LinkDrain
