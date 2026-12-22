import Kernel.Proofs.ProcessFileRegularCountCreate
import Kernel.Proofs.ProcessFilesOpenEffectDomain
import Kernel.Proofs.ProcessFileRegularCountRoot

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
open ProcessView.Files (Inode Applied PathAt AtPath generation)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c h a : PlatformState} {i : Fin 16} {j t l n k : Nat} {ip : Addr}

omit [Kernel.Proofs.NetworkConfig] in
private theorem pathLive {m : Ram} {path} {u : Inode}
    (atPath : AtPath m path u) (high : 4 ≤ u.val) : generation m u ≠ 0 := by
  cases atPath with
  | root => exact absurd high (by decide)
  | child _ _ _ live _ _ _ => exact live

private def selected (x : PlatformState) (p : Fin 16) (z : View) : Prop :=
  z.regs[0] = 0 → ∀ u : Inode, 4 ≤ u.val →
    u.val = (memLoad z.ram 0x123fee4 32).toNat → inoId x.cpu.external u.val = 0 →
    memLoad z.ram 0x629400 8 = 0 ∧ (¬ ∃ path, PathAt x p x.cpu.GPR[7].toNat path) ∧
    ∃ dir : Inode, dir.val = (SlotModel.ProcessRun.cwd x.cpu.external p).toNat ∧
      ¬ ∃ path, AtPath x.cpu.external path dir

private theorem resolveSelected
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
        selected (traceWith e sig b j) i z) := by
  have frame : Frame (fun q => Inputs q ∧ ¬ Paths.pathScratch q) h.cpu.external a.cpu.external := by
    apply out.frame.mono
    rintro q ⟨hp,avoid⟩
    refine ⟨hp,fun bad => avoid ?_⟩
    unfold Paths.pathScratch
    unfold FamilyFiles.Scratch at bad
    unfold Window at bad ⊢
    omega
  have src := arrivedSource (va := (traceWith e sig b j).cpu.GPR[7].toNat) ent call arr span frame
  obtain ⟨cost,walk⟩ := resolveRoot (k := k) (s := 0x123fe10) (ret := 0x203caf)
    handler inputs ks hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch (out.proc.trans proc)
    (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.buf,out.name]; decide) out.outputs (by decide)
  refine ⟨cost,CopyGuard.Caller.PlanCost.weaken walk ?_⟩
  rintro _ _ ⟨res,z,post,mt,domain,rooted⟩
  refine ⟨res,z,post.signed,mt,?_⟩
  intro ok u high idx free
  have zero : generation (traceWith e sig b j).cpu.external u = 0 := by
    rw [generation_read,free]
  rw [← out.ino] at idx
  constructor
  · apply Classical.byContradiction
    intro named
    obtain ⟨_,_,found⟩ := domain.named ok (by rw [out.name]; exact named)
    exact (found src.«meta» u idx).2.1 zero
  have links := (domainAtIssued ent call).links
  constructor
  · rintro ⟨path,given⟩
    have addr := congrArg BitVec.toNat (out.path.trans arr.scalar.fd)
    have lookup := post.lookup ok src addr links given
    exact pathLive (lookup.present u idx) high zero
  let d : Inode := ⟨_,inputs.cwd⟩
  refine ⟨d,?_,?_⟩
  · exact (congrArg BitVec.toNat src.cwd).symm
  rintro ⟨base,found⟩
  obtain ⟨_,atNode⟩ := rooted ok links src.«meta» found rfl u idx
  exact pathLive atNode high zero

private def selectedReturn (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (j : Nat) (i : Fin 16) (ip : Addr) : Resume.Post := fun t c =>
  c.cpu.CPL = 0 ∧ c.cpu.RIP = 0x200cae ∧
  ∃ l h, Arrived w e sig b j i ip 4 l h ∧ Span e sig (OpenPhys w e sig b) l h t c ∧
    ∃ z v, OpenResolved (view h).regs (view h).ram z ∧ selected (traceWith e sig b j) i z ∧
      Returned (view h).regs i z v ∧ Matches v (view c)

private theorem selectedPrefix
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0) :
    Resume.PrefixPlan e sig (Prior (Tick w e sig b)) (j+1) (traceWith e sig b (j+1))
      (selectedReturn w e sig b j i ip) := by
  apply (arrival ent call nr (by decide)).bind
  intro l h arrived
  have arr := arrived
  obtain ⟨k,a,pre,src,hist,rd,kc,_,_,hm,x,y,fresh,hd,mt⟩ := arrived
  have entry := allowedEntry ent.src src fresh hd mt cap
  obtain ⟨cost,path⟩ :=
    Kernel.Proofs.FileReplay.Kernel.Proofs.Direct.SlotModel.FsRun.SysOpen.Effect.openPlanWith
      (Q := selected (traceWith e sig b j) i)
      ent.src call pre src hist fresh hd mt entry rd kc hm
      (fun out => resolveSelected ent call arr entry.proc out)
  apply ((Resume.PlanCost.history path).toPrefix.map (Q := Prior (Tick w e sig b))
    (fun _ _ _ _ _ hit => ⟨.inr (.inr hit.1.2),hit.1.2.strong.1.1.1.kernel,hit.2⟩)).weaken
  rintro t c ⟨span,_,seg,z,v,res,lookup,ret,vm⟩
  exact ⟨seg.ready.core.priv,vm.pc.trans ret.pc,l,h,arr,span.map (fun _ _ _ _ _ tick => tick.1),
    z,v,res,lookup,ret,vm⟩

theorem selectedRootResult
    (ent : PhysicalEntry LiveQueueVisits w e sig b j i)
    (call : IssuedCall w e sig b j i n ip)
    (nr : (regRax (traceWith e sig b j).cpu).toNat = 4)
    (cap : ProcessRun.field (traceWith e sig b j) i ProcessRun.lm.procFsCapOff ≠ 0)
    (lt : j < l) (user : (traceWith e sig b l).cpu.CPL = 3) :
    ∃ t ≤ l, Applied (traceWith e sig b) j t ∧
    ∃ r h, Arrived w e sig b j i ip 4 r h ∧ Span e sig (OpenPhys w e sig b) r h t (traceWith e sig b t) ∧
    ∃ z v, OpenResolved (view h).regs (view h).ram z ∧
      (z.regs[0] = 0 → ∀ u : Inode, 4 ≤ u.val →
        u.val = (memLoad z.ram 0x123fee4 32).toNat → inoId (traceWith e sig b j).cpu.external u.val = 0 →
        memLoad z.ram 0x629400 8 = 0 ∧
        (¬ ∃ path, PathAt (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat path) ∧
        ∃ dir : Inode, dir.val = (SlotModel.ProcessRun.cwd (traceWith e sig b j).cpu.external i).toNat ∧
          ¬ ∃ path, AtPath (traceWith e sig b j).cpu.external path dir) ∧
      Returned (view h).regs i z v ∧ Matches v (view (traceWith e sig b t)) := by
  obtain ⟨t,le,app,_,_,out⟩ := atResult call.covered (selectedPrefix ent call nr cap)
    (fun _ _ h => ⟨h.1,h.2.1⟩) lt (.inl user)
  exact ⟨t,le,app,out⟩

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
