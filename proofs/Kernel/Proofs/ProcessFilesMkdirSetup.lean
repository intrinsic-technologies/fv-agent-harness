import Kernel.Proofs.ProcessFilesMkdirWith
import Kernel.Proofs.ProcessFilesMkdirResult
import Kernel.Proofs.ProcessFilesMkdirValue

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open SlotModel.SysTransition (AtDispatchEntry IssuedCall PidStep)
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.Paths (BodyTick)
open SlotModel (KernelHandler KernelState KernelChecked)
open SlotModel.FsRun
open SlotModel.FsRun.Paths (MkdirCall MkdirMissing)
open SlotModel.FsRun.Paths.VisitMkdir.Signed (OutcomeWith Room code_zero)
open RunGuardCold.Fresh (HistKept Tick Replied finishAt)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t l n : Nat} {ip : Addr}

def ResolveWith (Q : View → View → Prop) (w : InitialWorld) (e : PlatformEnv)
    (sig : SignalSchedule) (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Prop :=
  ∀ {l : Nat} {h : PlatformState}, Arrived w e sig b j i ip 12 l h →
    ∀ {k : Nat} {a : PlatformState} {x : View},
    MkdirCall i (view h).regs (view h).ram x → Matches x (view a) →
    Span e sig (KernelChecked w e sig) l h k a →
    KernelHandler w e sig → FamilyFiles.ResolveInputs w e i a →
    KernelState a → restricted w a.cpu.external →
    ∃ cost, Ordinary.Cost e sig (Resolve.CallTickS w e sig) cost k a (fun t c =>
      Resolve.CallResult w e sig k a 0x123fe00 0x204628 t c ∧
      ∃ z, Resolve.Signed.Post (view a) 0x123fe00 0x204628 z ∧ Matches z (view c) ∧ Q (view h) z)

def MkdirAtWith (Q : View → View → Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  Replied w e sig b j i ip t c ∧ (view c).regs[0] ≠ KernelObjects.Dispatch.kBlock ∧ j+1+1 ≤ t ∧
    ∃ l h, Arrived w e sig b j i ip 12 l h ∧ Span e sig (BodyTick w e sig b) l h t c ∧
      OutcomeWith (Q (view h)) i (view h).regs (view h).ram (view c)

theorem mkdirPlanWith {Q : View → View → Prop} (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 12)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (resolve : ResolveWith Q w e sig b j i ip) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (MkdirAtWith Q w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have resolver := @resolve _ _ arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩ := arrived
  obtain ⟨cost,pos,path⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Paths.VisitMkdir.Signed.bodyWith (Q := Q (view h))
      ent.src call pre src hist fresh hd mt (allowedEntry ent.src src fresh hd mt cap) rd kc hm resolver
  have lo := pre.fold (fun u _ => j+1 ≤ u) (Nat.le_refl _) (fun _ _ _ _ p _ _ => Nat.le.step p)
  have le := hist.fold (fun u _ => j+1 ≤ u) lo (fun _ _ _ _ p _ _ => Nat.le.step p)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b)) (fun _ _ _ _ _ hit =>
    ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,long,en,nb,_,post⟩
  exact ⟨finishAt ent.src call pre src hist rd kp dk fresh hd mt en,
    nb,by omega,l,h,⟨k,a,pre,src,hist,rd,kc,kp,dk,hm,x,y,fresh,hd,mt⟩,span.map (fun _ _ _ _ _ z => z.1),post⟩

theorem mkdirResultWith {Q : View → View → Prop} (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 12)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (resolve : ResolveWith Q w e sig b j i ip)
    (lt : j < l) (seen : (traceWith e sig b l).cpu.CPL = 3 ∨
      (traceWith e sig b l).cpu.RIP = 0x200cae) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧ MkdirAtWith Q w e sig b j i ip t (traceWith e sig b t) :=
  atResult call.covered (mkdirPlanWith ent call nr cap resolve)
    (fun _ _ h => ⟨h.1.ready.core.priv,h.1.reply.pc⟩) lt seen

def Setup (i : Fin 16) (h z : View) : Prop :=
  z.regs[0] = 0 ∧ (MkdirMissing z → Room i h.regs z)

theorem MkdirAtWith.setup (out : MkdirAtWith (Setup i) w e sig b j i ip t c) :
    c.cpu.GPR[0] = 0 ∨ c.cpu.GPR[0] = 0xffffffffffffffef := by
  obtain ⟨_,_,_,_,_,_,_,_,_,z,_,_,_,⟨ok,room⟩,_,v,rel,result⟩ := out
  change (view c).regs[0] = 0 ∨ (view c).regs[0] = 0xffffffffffffffef
  rw [rel.regs]
  rcases result with ⟨a,early,ret⟩ | ⟨missing,failed | made⟩
  · rcases early with ⟨bad,_⟩ | ⟨_,_,rfl⟩
    · exact (bad ok).elim
    exact .inr ret.value
  · obtain ⟨_,_,_,_,_,_,blocked⟩ := failed
    exact (blocked (room missing)).elim
  obtain ⟨_,p,_,_,_,_,_,hi,_,_,_,_,ret⟩ := made
  exact .inl (ret.value.trans (code_zero hi))

end Kernel.Proofs.Direct.ProcessFiles
