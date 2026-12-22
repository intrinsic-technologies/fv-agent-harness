import Kernel.Proofs.ProcessFilesChmodSpec
import Kernel.Proofs.ProcessFilesChmodPlan
import Kernel.Proofs.ProcessFilesPhysical
import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesScalarReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun
open SlotModel.FsRun.FamilyFiles (allowedEntry ChmodCall)
open SlotModel (KernelHandler KernelState KernelChecked)
open RunGuardCold.Fresh (Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b : PlatformState} {i : Fin 16} {j l n : Nat} {ip : Addr} {Q : View → Prop}

def ChmodResolver (Q : View → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Prop :=
  ∀ {l : Nat} {h : PlatformState}, Arrived w e sig b j i ip 10 l h →
    FamilyFiles.AllowedEntry i (view h) →
    ∀ {t c}, ChmodCall (view h).regs (view h).ram (view c) →
      Span e sig (KernelChecked w e sig) l h t c → KernelHandler w e sig →
      FamilyFiles.ResolveInputs w e i c → KernelState c → restricted w c.cpu.external →
      ∃ p, Ordinary.Cost e sig (Resolve.CallTickS w e sig) p t c
        (VisitChmod.Resolved Q w e sig t c)

def ChmodAt (Q : View → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 10 l h ∧ Span e sig (VisitChmod.Steps w e sig b) l h t c ∧
      VisitChmod.Outcome Q i (view h) (view c)

theorem chmodPlan (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 10)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (resolve : ChmodResolver Q w e sig b j i ip) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (ChmodAt Q w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have resolver := @resolve _ _ arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  have entry := allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.ChmodReplay.Kernel.Proofs.Direct.SlotModel.FsRun.VisitChmod.body (Q := Q)
      ent.src call pre src hist fresh hd mt entry rd kc hm (resolver entry)
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (by
    rintro _ _ _ _ _ ⟨leaf | tick,away⟩
    · have step := FamilyFiles.leafHistory leaf
      exact ⟨.inr (.inl step),step.1.kernel.priv.1,away⟩
    exact ⟨.inr (.inr tick.2),tick.2.strong.1.1.1.kernel,away⟩)).weaken
  rintro t c ⟨span,long,en,nb,post⟩
  exact ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,
    nb,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,
    span.map (fun _ _ _ _ _ z => z.1),post⟩

theorem chmodResult (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 10)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (resolve : ChmodResolver Q w e sig b j i ip)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ ChmodAt Q w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (chmodPlan ent call nr cap resolve)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

theorem chmodSigned : ChmodResolver (fun _ => True) w e sig b j i ip := by
  intro _ _ _ entry t c out _ handler inputs kc hm
  obtain ⟨p,_,path⟩ : ∃ p, 0 < p ∧ Ordinary.Cost e sig (Resolve.CallTickS w e sig) p t c
      (Resolve.Signed.CallResult w e sig t c 0x123fe30 0x204342) := by
    refine Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Resolve.Signed.resolvePlanS
      handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch (out.proc.trans entry.proc)
      ?_ inputs.layout inputs.tree inputs.back inputs.slot ?_ ?_ out.outputs (by decide)
      inputs.cwd inputs.parents
    · rw [out.buf]
      exact ⟨by decide,by decide⟩
    · rw [out.name]
      exact ⟨by decide,by decide⟩
    · rw [out.name,out.buf]
      decide
  refine ⟨p,Resume.PlanCost.weaken path ?_⟩
  intro _ _ done
  obtain ⟨_,post,mt⟩ := done.result
  exact ⟨done.original,by rw [mt.regs]; exact post.bad,trivial⟩

theorem chmodWords : WordsFor w e sig b 10 := by
  intro i j n ip l ent call nr _ lt user
  apply FileAnswer.words
  by_cases cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff = 0
  · exact denialReady ent call (by rw [nr]; unfold CheckedNumber; decide) cap lt user
  obtain ⟨t,le,app,rp,nb,long,_⟩ := chmodResult ent call nr cap chmodSigned lt (.inl user)
  exact scalarReady ent call app le user rp nb long

end Kernel.Proofs.Direct.ProcessFiles
