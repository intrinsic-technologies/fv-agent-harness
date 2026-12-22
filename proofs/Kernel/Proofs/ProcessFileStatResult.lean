import Kernel.Proofs.ProcessFileStatBodyReplay
import Kernel.Proofs.ProcessFileStatSpec
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessFilesScalarReady
import Kernel.Proofs.ProcessFilesChmodSourceSpec
import Kernel.Proofs.ProcessFilesScalarInput

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun
open SlotModel.FsRun.FamilyFiles (allowedEntry StatCall)
open SlotModel.FsRun.FamilyFiles.VisitStatPath (VStatTick)
open SlotModel (KernelHandler KernelState KernelChecked)
open RunGuardCold.Fresh (Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr} {Q : PlatformState → Prop}

def StatAt (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t

def StatResolver (Q : PlatformState → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Prop :=
  ∀ {l h}, Arrived w e sig b j i ip 8 l h → FamilyFiles.AllowedEntry i (view h) →
    ∀ {t c}, StatCall (view h).regs (view h).ram (view c) →
      Span e sig (KernelChecked w e sig) l h t c → KernelHandler w e sig →
      FamilyFiles.ResolveInputs w e i c → KernelState c → restricted w c.cpu.external →
      ∃ p, Ordinary.Cost e sig (Resolve.CallTickS w e sig) p t c (fun u d =>
        Resolve.CallResult w e sig t c 0x123fe10 0x204282 u d ∧
        ((view d).regs[0] ≠ 0 → (view d).regs[0].msb = true) ∧
        Q d)

theorem statLookup (plan : ProcessPath.Plan) (arrivedSource : ArrivedSource)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (links : ProcessPath.Links (traceWith e sig b j).cpu.external) :
    StatResolver (FamilyFiles.StatData.Lookup (traceWith e sig b j) i) w e sig b j i ip := by
  intro l h arr entry t c out span handler inputs kc hm
  have source : ProcessPath.Source (traceWith e sig b j) c i
      (traceWith e sig b j).cpu.GPR[7].toNat := by
    apply arrivedSource ent call arr span
    refine out.frame.mono fun p hp => ⟨hp.1,?_⟩
    intro bad
    apply hp.2
    unfold FamilyFiles.Scratch Window at bad
    unfold Paths.pathScratch Window
    omega
  have va := congrArg BitVec.toNat (out.path.trans arr.scalar.fd)
  obtain ⟨p,_,resolve⟩ := plan (k := t) (s := 0x123fe10) (ret := 0x204282)
    handler inputs kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch
    (out.proc.trans entry.proc)
    (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.name,out.buf]; decide) out.outputs (by decide)
  refine ⟨p,Resume.PlanCost.weaken resolve ?_⟩
  rintro _ d ⟨res,z,post,mt⟩
  refine ⟨res,by rw [mt.regs]; exact post.signed.bad,?_⟩
  intro ok u eq path given
  rw [mt.regs] at ok
  apply (post.lookup ok source va links given).present u
  have area : Inside Inputs 0x123fefc 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro q lo hi
    simp only [BitVec.reduceToNat] at lo hi
    exact SlotModel.Workspace.input (.inr (.inl ⟨by omega,by omega⟩))
  rw [out.ino,← mt.mem.load (n := 32) area]
  exact eq

def StatVisit (Q : PlatformState → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  StatAt w e sig b j i ip t c ∧
    ∃ l h, Arrived w e sig b j i ip 8 l h ∧ Span e sig (VStatTick w e sig i b) l h t c ∧
      FamilyFiles.StatData.Outcome Q h i c

theorem statVisitPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 8)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (resolve : StatResolver Q w e sig b j i ip) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (StatVisit Q w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have resolver := @resolve _ _ arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have entry := allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.FileStatReplay.Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData.body (Q := Q)
      ent.src call pre src hist fresh hd mt entry rd kc hm (resolver entry)
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,⟨en,nb⟩,post⟩
  exact ⟨⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,nb,by omega⟩,
    l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,
    span.map (fun _ _ _ _ _ z => z.1),post⟩

theorem statVisitResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 8)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (resolve : StatResolver Q w e sig b j i ip)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ StatVisit Q w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (statVisitPlan ent call nr cap resolve)
    (fun _ _ h => ⟨h.1.1.ready.core.priv,h.1.1.reply.pc⟩) lt seen

end Kernel.Proofs.Direct.ProcessFiles
