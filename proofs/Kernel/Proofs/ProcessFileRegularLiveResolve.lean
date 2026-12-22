import Kernel.Proofs.ProcessFileRegularLiveCwd
import Kernel.Proofs.ProcessFilesOpenEffectDomain
import Kernel.Proofs.ProcessFilesFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.Ramfs
open SlotModel.SysTransition (IssuedCall)
open SlotModel.FsRun
open SlotModel.FsRun.FamilyFiles (allowedEntry)
open SlotModel.FsRun.SysOpen (OpenCall OpenResolved OpenPhys)
open SlotModel.FsRun.SysOpen.Effect (Returned)
open RunGuardCold.Fresh (Tick)
open NetRun.DenialVisit (PhysicalEntry LiveQueueVisits)
open ProcessView.Files (Inode Applied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h a : PlatformState} {i : Fin 16} {j t l n k : Nat} {ip : Addr}

private def liveSelection (m : Ram) (z : View) : Prop :=
  z.regs[0] = 0 → ∀ u : Inode,
    u.val = (memLoad z.ram 0x123fee4 32).toNat → inoId m u.val ≠ 0

private theorem resolveLive (plan : LivePlan)
    (parents : Parents (traceWith e sig b j).cpu.external)
    (old : both (traceWith e sig b j).cpu.external)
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
        liveSelection (traceWith e sig b j).cpu.external z) := by
  have frame : Frame (fun q => Inputs q ∧ ¬ Paths.pathScratch q) h.cpu.external a.cpu.external := by
    apply out.frame.mono
    rintro q ⟨hp,avoid⟩
    refine ⟨hp,fun bad => avoid ?_⟩
    unfold Paths.pathScratch
    unfold FamilyFiles.Scratch at bad
    unfold Window at bad ⊢
    omega
  have src := arrivedSource (va := (traceWith e sig b j).cpu.GPR[7].toNat) ent call arr span frame
  obtain ⟨cost,_,walk⟩ := plan (k := k) (s := 0x123fe10) (ret := 0x203caf)
    handler inputs ks hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch (out.proc.trans proc)
    (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.buf,out.name]; decide) out.outputs (by decide)
  refine ⟨cost,CopyGuard.Caller.PlanCost.weaken walk ?_⟩
  rintro _ _ ⟨res,z,post,mt,_,live⟩
  refine ⟨res,z,post.signed,mt,?_⟩
  intro ok u idx
  let d : Inode := ⟨_,inputs.cwd⟩
  have dir := cwdLive ent call old d (congrArg BitVec.toNat src.cwd).symm
  rw [← out.ino] at idx
  exact live.selected ok src.«meta» parents (d := d) rfl dir u idx

private def liveReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
  ∃ l h, Arrived w e sig b j i ip 4 l h ∧ Span e sig (OpenPhys w e sig b) l h t c ∧
    ∃ z v, OpenResolved (view h).regs (view h).ram z ∧ liveSelection (traceWith e sig b j).cpu.external z ∧
      Returned (view h).regs i z v ∧ Matches v (view c)

private theorem livePrefix (plan : LivePlan)
    (parents : Parents (traceWith e sig b j).cpu.external)
    (old : both (traceWith e sig b j).cpu.external)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (liveReturn w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have arr := arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,hm,x,y,fresh,hd,mt⟩ := arrived
  have entry := allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,path⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect.openPlanWith
      (Q := liveSelection (traceWith e sig b j).cpu.external)
      ent.src call pre src hist fresh hd mt entry rd kc hm
      (fun out => resolveLive plan parents old ent call arr entry.proc out)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ hit => ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,_,seg,z,v,res,lookup,ret,vm⟩
  exact ⟨seg.ready.core.priv,vm.pc.trans ret.pc,l,h,arr,span.map (fun _ _ _ _ _ tick => tick.1),
    z,v,res,lookup,ret,vm⟩

theorem selectedLive (plan : LivePlan)
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (parents : Parents (traceWith e sig b j).cpu.external)
    (old : both (traceWith e sig b j).cpu.external)
    (app : Applied (traceWith e sig b) j t) :
    ∃ r h, Arrived w e sig b j i ip 4 r h ∧
      Span e sig (OpenPhys w e sig b) r h t (traceWith e sig b t) ∧
      ∃ z v, OpenResolved (view h).regs (view h).ram z ∧
        (z.regs[0] = 0 → ∀ u : Inode,
          u.val = (memLoad z.ram 0x123fee4 32).toNat →
          inoId (traceWith e sig b j).cpu.external u.val ≠ 0) ∧
        Returned (view h).regs i z v ∧ Matches v (view (traceWith e sig b t)) := by
  obtain ⟨r,_,seen,_,_,out⟩ :=
    atResult call.covered (livePrefix plan parents old ent call nr cap)
      (fun _ _ h => ⟨h.1,h.2.1⟩) app.order (.inr app.pc)
  have eq := unique seen app
  subst r
  exact out

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
