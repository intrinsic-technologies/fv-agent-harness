import Kernel.Proofs.NicAdminLoadReady
import Kernel.Proofs.FlowCertReplay

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Runtime.Syntax X86.Machine.Hardware
open FlowCert
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c : PlatformState} {o : StepObs} {i k : Nat} {pc : Addr}
  {t : BusCpu} {op : Form} {eff : Effect}

omit [Kernel.Proofs.NetworkConfig] in
theorem LoadIssue.uniform (h : LoadIssue e b t eff) : DmaUniform e b t :=
  ⟨h.step,h.replay⟩

theorem LoadIssue.service (h : LoadIssue e b t eff) (pre : Live.Ready w e b) :
    Nmi.LiveServiced w e b t (complete e b t).1 (complete e b t).2 := by
  have hw := pre.cpu.world
  have priv : t.CPL = 0 := Eq.trans (congrArg (·.CPL) h.raw.fixed) pre.cpu.core.priv
  have keep : Frame (NicMemory Kernel.Spec.PinnedKernel.pinnedKernel w) b.cpu.external t.external.ram := by
    rw [h.ram]
    exact Frame.refl _
  obtain ⟨frame,tail,post⟩ := Service.precise (e := e) (t := t) hw pre.precise keep
  obtain ⟨rd,wr⟩ := h.raw.port.empty
  have cs : b.cpu.CS = kcs := pre.cpu.core.cs
  exact ⟨h.step.retire,h.step.safe (by rw [cs]; rfl) (.inl priv),
    h.uniform.privateStep hw pre.dma pre.bar h.step.retire,h.uniform.noMmio hw,
    ⟨rd,wr,Service.precise_mmio (e := e) (t := t) hw pre.precise keep⟩,
    congrArg List.reverse (show t.external.writesRev = [] by rw [h.bus]; rfl),
    rfl,rfl,rfl,rfl,rfl,frame,post,tail⟩

theorem LoadSite.measure (site : LoadSite pc op) (pre : Live.Ready w e b)
    (backed : DmaBacked b.cpu.external) (ip : b.cpu.RIP = pc) (guard : op.guard (view b))
    (clear : ¬ Resume.Pending (raiseSignal (sig i) b)) :
    ∃ c o, LoadWitness w e sig pc op i b c o := by
  let a := raiseSignal (sig i) b
  have ha : Live.Ready w e a := pre.raise _
  have viewEq : view a = view b := view_raise (sig i) b
  have memEq : a.cpu.external = b.cpu.external := (raised_fields (sig i) b).2.2.2.2.1
  have addr : a.cpu.RIP = pc := (congrArg View.pc viewEq).trans ip
  have alt : DmaBacked a.cpu.external := memEq.symm ▸ backed
  obtain ⟨t,issue⟩ := LoadSite.issue (op := op) (addr.symm ▸ site) ha alt clear
    (viewEq.symm ▸ guard) (reading e sig op i b)
  have svc := issue.service ha
  have post := issue.ready ha svc
  have res := issue.result pre.cpu.world svc
  have edge : Edge e sig i b (complete e a t).1 (complete e a t).2 := svc.exactStep
  rw [viewEq] at res issue
  refine ⟨_,_,site,ip,pre,backed,guard,clear,edge,
    ⟨svc.safe,svc.privateStep,svc.noMmio,svc.quiet,svc.uart,?_,svc.precise,
      edge.timing.2.2.1,?_⟩,res,t,issue,svc⟩
  · rw [← memEq]
    apply svc.fixedFrame pre.cpu.world
    rw [issue.ram]
    exact Frame.refl _
  · intro del
    exact Bool.noConfusion (post.cpu.free.symm.trans del.2)

inductive Paused (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check
  | enter {i b d c o r} : Live.Ready w e b → Nmi.LiveRoundTrip w e sig i b d c o r →
      Paused w e sig i b d o
  | leave {i b d c o r} : Nmi.LiveRoundTrip w e sig i b d c o r →
      Paused w e sig (i+1) d c r

theorem Paused.quiet (h : Paused w e sig i b c o) : NicExec.Quiet w e sig i b c o := by
  cases h with
  | enter h trip => exact .enter h trip
  | leave trip => exact .leave trip

def LoadCheck (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Paused w e sig k a c o ∨ ∃ pc op, LoadWitness w e sig pc op k a c o

theorem loadTracked (h : LoadCheck w e sig i b c o) : Live.Tracked w e sig i b c o := by
  rcases h with pause | ⟨_,_,step⟩
  · exact pause.quiet.tracked
  · exact step.tracked

structure LoadResult (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (pc : Addr) (op : Form) (i : Nat) (b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  ready : Live.Ready w e c
  backed : DmaBacked c.cpu.external
  frame : Frame (Resume.StableByte w) b.cpu.external c.cpu.external
  last : ∃ k a o, j = k+1 ∧ Span e sig (Paused w e sig) i b k a ∧
    Matches (view b) (view a) ∧ Frame (Resume.StableByte w) b.cpu.external a.cpu.external ∧
    LoadWitness w e sig pc op k a c o

theorem LoadSite.plan (site : LoadSite pc op) (he : EnvValid c6iMetalLayout e)
    (pre : Live.Ready w e b) (backed : DmaBacked b.cpu.external)
    (ip : b.cpu.RIP = pc) (guard : op.guard (view b)) :
    Resume.PlanCost e sig (LoadCheck w e sig) 1 i b (LoadResult w e sig pc op i b) := by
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
    exact ⟨c,o,wit.edge,.inr ⟨pc,op,wit⟩,⟨wit.after,wit.backedAfter,fr.trans wit.frame,
      k,a,o,rfl,path,mt,fr,wit⟩,wit.carries⟩
  · rintro k a _ _ ⟨ha,ba,path,mt,fr⟩ go
    have here : a.cpu.RIP = pc := mt.pc.trans ip
    obtain ⟨d,c,o,r,trip⟩ := Nmi.liveRoundTripWitness ha.cpu.world he ha.cpu ha.context
      (here.symm ▸ site.bytes.1) ha.precise ha.dma ha.bar go
    have det : Resume.Detour e sig (Paused w e sig) k a (k+2) c :=
      trip.trip.detour (.enter ha trip) (.leave trip)
    have q := det.map (Q := NicExec.Quiet w e sig) (fun _ _ _ _ _ p => p.quiet)
    exact ⟨_,c,det.map (fun _ _ _ _ _ p => .inl p),⟨ha.resume trip,
      NicExec.dmaThrough q.span ha.dma ba,path.trans det.span,mt.trans (Live.resumeMatches trip),
      fr.trans trip.trip.restore.frame⟩,trip.consumes⟩

end Kernel.Proofs.Direct.NicAdmin
