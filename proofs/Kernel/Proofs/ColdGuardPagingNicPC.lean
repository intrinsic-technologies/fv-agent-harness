import Kernel.Proofs.ColdGuardPagingNicAddress
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.NicAdminLoadPlan
import Kernel.Proofs.NicBarPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Kernel.Proofs.Registry
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {pc : Addr} {i : Nat}

namespace NicBar
variable {next base : Addr} {r : BitVec 5} {off : Nat} {src : Source}

theorem At.planPC (site : At pc next r base off src) (he : EnvValid c6iMetalLayout e)
    (h : Ready w e b) (ip : b.cpu.RIP = pc) (reg : (view b).reg r = base) :
    Resume.PlanCost e sig (PC.protect (Checked w e sig)) 1 i b (Result w e sig next off src i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Ready w e a ∧ Span e sig (Interruption w e sig) i b k a ∧
      Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨h,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ blocked
    let x := raiseSignal (sig k) a
    have hx := ha.raise (sig k)
    have clear : ¬ Resume.Pending x := fun p => blocked ⟨p,hx.cpu.free,hx.cpu.run.movss⟩
    have atPc : x.cpu.RIP = pc := (congrArg View.pc (view_raise (sig k) a)).trans (mt.pc.trans ip)
    have atReg : (view x).reg r = base := by
      rw [view_raise,View.reg,mt.regs]
      exact reg
    obtain ⟨t,issue⟩ := site.issue hx.toReady clear hx.root hx.boot hx.slots hx.backed atPc atReg
    have edge : Edge e sig k a (complete e x t).1 (complete e x t).2 := issue.step.retire
    have done : Retirement w e sig next off src k a (complete e x t).1 (complete e x t).2 :=
      ⟨ha,clear,⟨pc,r,base,site,mt.pc.trans ip,by rw [View.reg,mt.regs]; exact reg⟩,t,issue,rfl,rfl⟩
    have same : Matches (view b) (view x) := by rw [view_raise]; exact mt
    have ev : (complete e x t).1.cpu.Current_Event = x.cpu.Current_Event :=
      congrArg (·.Current_Event) issue.fixed
    refine ⟨_,_,edge,⟨.inr ⟨next,off,src,done⟩,
      fun eq => site.notExec ((mt.pc.trans ip).symm.trans eq)⟩,
      ⟨issue.ready hx,issue.raw.pc,?_,?_,k,a,_,rfl,path,mt,stable,edge,done⟩,
      fun pending => ev.symm.trans pending⟩
    · exact issue.raw.regs.trans same.regs
    · exact issue.raw.flags.trans same.flags
  · rintro k a _ _ ⟨ha,path,mt,stable⟩ go
    have atPc : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,u,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (atPc.symm ▸ site.text) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Interruption w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha.toReady trip) (.leave trip)
    have checked := PC.detour (P := Checked w e sig) trip.trip
      (fun eq => site.notExec (atPc.symm.trans eq))
      (.inl (.enter ha.toReady trip)) (.inl (.leave trip))
    exact ⟨_,c,checked,⟨ha.resume trip,path.trans det.span,
      mt.trans (Live.resumeMatches trip),stable.trans trip.trip.restore.frame⟩,trip.consumes⟩

end NicBar

namespace NicAdmin
open FlowCert
variable {op : Form}

theorem LoadSite.planPC (site : LoadSite pc op) (he : EnvValid c6iMetalLayout e)
    (pre : Live.Ready w e b) (backed : DmaBacked b.cpu.external)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b))
    (noExec : pc ≠ KernelLinkMap.pinned.execCloexecPc) :
    Resume.PlanCost e sig (PC.protect (LoadCheck w e sig)) 1 i b (LoadResult w e sig pc op i b) := by
  refine Live.single (G := Resume.Eligible sig)
    (I := fun k a => Live.Ready w e a ∧ DmaBacked a.cpu.external ∧
      Span e sig (Paused w e sig) i b k a ∧ Matches (view b) (view a) ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨pre,backed,.zero _ _,.refl _,.refl _⟩ ?_ ?_
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ blocked
    have raised := ha.raise (sig k)
    have clear : ¬ Resume.Pending (raiseSignal (sig k) a) :=
      fun p => blocked ⟨p,raised.cpu.free,raised.cpu.run.movss⟩
    obtain ⟨c,o,wit⟩ := site.measure ha ba (mt.pc.trans ip) (site.stable mt guard).1 clear
    exact ⟨c,o,wit.edge,⟨.inr ⟨pc,op,wit⟩,
      fun eq => noExec ((mt.pc.trans ip).symm.trans eq)⟩,⟨wit.after,wit.backedAfter,fr.trans wit.frame,
      k,a,o,rfl,path,mt,fr,wit⟩,wit.carries⟩
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ go
    have here : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ site.bytes.1) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Paused w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha trip) (.leave trip)
    have q := det.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ p => p.quiet)
    have checked := PC.detour (P := LoadCheck w e sig) trip.trip
      (fun eq => noExec (here.symm.trans eq))
      (.inl (.enter ha trip)) (.inl (.leave trip))
    exact ⟨_,c,checked,⟨ha.resume trip,
      NicExec.dmaThrough q.span ha.dma ba,path.trans det.span,mt.trans (Live.resumeMatches trip),
      fr.trans trip.trip.restore.frame⟩,trip.consumes⟩

end NicAdmin
end Kernel.Proofs.Direct
