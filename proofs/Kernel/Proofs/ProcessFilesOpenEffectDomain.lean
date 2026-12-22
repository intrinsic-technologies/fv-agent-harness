import Kernel.Proofs.ProcessFilesOpenEffectRow
import Kernel.Proofs.ProcessPathSemanticsDomain

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.OpenResult
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.SysOpen (OpenCall OpenResolved OpenPhys)
open SlotModel.FsRun.SysOpen.Effect (Returned)
open RunGuardCold.Fresh (Tick)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied PathAt)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h a : PlatformState} {i : Fin 16} {j t l n k : Nat} {ip : Addr}

structure DomainLookup (x : PlatformState) (i : Fin 16) (z : View) : Prop where
  lookup : Lookup x i z
  missing : z.regs[0] = 0 → memLoad z.ram 0x123fee4 32 = 0xffffffff →
    ∃ name, ProcessPath.Name z.ram 0x629400 name ∧
      ProcessPath.Absent x.cpu.external (memLoad z.ram 0x123fee0 32).toNat name

theorem resolveDomain (plan : ProcessPath.DomainPlan) (source : ArrivedSource)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (arr : Arrived w e sig b j i ip 4 l h)
    (proc : (view h).regs[7] = Direct.ProcessRun.entryAddr i)
    (out : OpenCall (view h).regs (view h).ram (view a))
    (span : Span e sig (SlotModel.KernelChecked w e sig) l h k a)
    (handler : SlotModel.KernelHandler w e sig) (inputs : FamilyFiles.ResolveInputs w e i a)
    (ks : SlotModel.KernelState a) (hm : restricted w a.cpu.external) :
    ∃ cost, Ordinary.Cost e sig (Resolve.CallTickS w e sig) cost k a (fun t c =>
      Resolve.CallResult w e sig k a 0x123fe10 0x203caf t c ∧
      ∃ z, Resolve.Signed.Post (view a) 0x123fe10 0x203caf z ∧ Matches z (view c) ∧
        DomainLookup (traceWith e sig b j) i z) := by
  have frame : Frame (fun q => Inputs q ∧ ¬ Paths.pathScratch q) h.cpu.external a.cpu.external := by
    apply out.frame.mono
    rintro q ⟨hp,avoid⟩
    refine ⟨hp,fun bad => avoid ?_⟩
    unfold Paths.pathScratch
    unfold FamilyFiles.Scratch at bad
    unfold Window at bad ⊢
    omega
  have src := source (va := (traceWith e sig b j).cpu.GPR[7].toNat) ent call arr span frame
  obtain ⟨cost,_,walk⟩ := plan (k := k) (s := 0x123fe10) (ret := 0x203caf)
    handler inputs ks hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch (out.proc.trans proc)
    (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.buf,out.name]; decide) out.outputs (by decide)
  refine ⟨cost,CopyGuard.Caller.PlanCost.weaken walk ?_⟩
  rintro _ _ ⟨res,z,post,mt,domain⟩
  refine ⟨res,z,post.signed,mt,?_,?_⟩
  · intro links ok path found
    have addr := congrArg BitVec.toNat (out.path.trans arr.scalar.fd)
    have lookup := post.lookup ok src addr links found
    rw [out.dir,out.ino,out.name] at lookup
    exact lookup
  · intro ok missing
    obtain ⟨name,srcName,absent⟩ :=
      domain.missing ok (by rw [out.ino]; exact missing)
    have neg := absent src.«meta»
    rw [out.name] at srcName
    rw [out.dir] at neg
    exact ⟨name,srcName,neg⟩

def AtDomainReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
  ∃ l h, Arrived w e sig b j i ip 4 l h ∧ Span e sig (OpenPhys w e sig b) l h t c ∧
    ∃ z v, OpenResolved (view h).regs (view h).ram z ∧ DomainLookup (traceWith e sig b j) i z ∧
      Returned (view h).regs i z v ∧ Matches v (view c)

theorem domainPrefixPlan (plan : ProcessPath.DomainPlan) (source : ArrivedSource)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (AtDomainReturn w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have arr := arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,hm,x,y,fresh,hd,mt⟩ := arrived
  have entry := allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,path⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect.openPlanWith
      (Q := DomainLookup (traceWith e sig b j) i)
      ent.src call pre src hist fresh hd mt entry rd kc hm
      (fun out => resolveDomain plan source ent call arr entry.proc out)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ hit => ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,_,seg,z,v,res,lookup,ret,vm⟩
  exact ⟨seg.ready.core.priv,vm.pc.trans ret.pc,l,h,arr,span.map (fun _ _ _ _ _ tick => tick.1),
    z,v,res,lookup,ret,vm⟩

theorem domainResult (plan : ProcessPath.DomainPlan) (source : ArrivedSource)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨ (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ AtDomainReturn w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (domainPrefixPlan plan source ent call nr cap)
    (fun _ _ h => ⟨h.1,h.2.1⟩) lt seen

end Kernel.Proofs.Direct.ProcessFiles.OpenResult

namespace Kernel.Proofs.Direct.ProcessFiles.Regular
open X86 X86.Machine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

theorem openDomainRow {P : Ram → Prop} (plan : ProcessPath.DomainPlan)
    (denied : DenialRow P) (frame : ReplyFrame P) (schedule : AfterAnswer P)
    (step : AtResult P OpenResult.AtDomainReturn) : CallRow P (fun nr => nr = 4) := by
  intro w e sig b j i n ip l ent call nr cov next old
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denied ent call (by rw [nr]; unfold CheckedNumber; decide) cap cov next old
  obtain ⟨t,le,app,rp,nb,long,_⟩ := openResult ent call nr cap next.order (.inl next.user)
  obtain ⟨u,_,seen,stop⟩ :=
    OpenResult.domainResult plan arrivedSource ent call nr cap next.order (.inl next.user)
  have eq := unique seen app
  subst u
  exact wide frame schedule ent call cov next le rp nb long (step ent call stop old)

end Kernel.Proofs.Direct.ProcessFiles.Regular
