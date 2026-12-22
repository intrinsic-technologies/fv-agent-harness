import Kernel.Proofs.ProcessFileStatCopy

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.RunGuardCold.Fresh (HistKept)
open Kernel.Proofs.Direct.SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open ProcessView.Files (Inode PathAt AtPath)
open VisitStatPath (VStatTick VStep vFollowLeaf vResolveS)
open Direct.LoaderBoundary (AvoidCert)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
    {b a h : PlatformState} {j k l n : Nat} {i : Fin 16} {ip : Addr} {x y : View}

def Lookup (p : PlatformState) (i : Fin 16) (c : PlatformState) : Prop :=
  (view c).regs[0] = 0 → ∀ u : Inode, u.val = indexOf c →
    ∀ path, PathAt p i p.cpu.GPR[7].toNat path → AtPath p.cpu.external path u

def Outcome (Q : PlatformState → Prop) (h : PlatformState) (i : Fin 16) (f : PlatformState) : Prop :=
  ∃ c, Frame (fun q => Inputs q ∧ ¬ Scratch q) h.cpu.external c.cpu.external ∧
    Q c ∧ Answer h c f i

theorem body {Q : PlatformState → Prop}
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 8 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external)
    (resolve : ∀ {t c}, StatCall (view h).regs (view h).ram (view c) →
      Span e sig (KernelChecked w e sig) l h t c →
      KernelHandler w e sig → ResolveInputs w e i c → KernelState c → restricted w c.cpu.external →
      ∃ cost, Resume.PlanCost e sig (Resolve.CallTickS w e sig) cost t c (fun u d =>
        Resolve.CallResult w e sig t c 0x123fe10 0x204282 u d ∧
        ((view d).regs[0] ≠ 0 → (view d).regs[0].msb = true) ∧ Q d)) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (VStatTick w e sig i b) cost l h (fun t f =>
      StatEnd w e sig b l h t f ∧ Outcome Q h i f) := by
  have pc : (view h).pc = 0x204250 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have front := vFollowLeaf (B := VStep w e sig i) (base := b) (k := l) handler rd kc
    (fun hit => .inl hit) (AvoidCert.atPc pc
      (statCall (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap))
  let endAt := fun t f => StatEnd w e sig b l h t f ∧ Outcome Q h i f
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (14+m) l h endAt by
    obtain ⟨m,path⟩ := this
    exact ⟨14+m,by omega,path⟩
  apply RunGuardCold.Cost.bindVariable front
  rintro t c ⟨steps,first,z,inv,rel⟩
  have out := inv.transfer rel
  have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
  have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
    fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
  obtain ⟨p,plan⟩ := resolve out steps handler inputs first.kernel hc
  have middle := vResolveS (B := VStep w e sig i) (base := b) rd.world hc
    (fun hit => .inr (.inl hit)) plan
  suffices ∃ m, Resume.PlanCost e sig (VStatTick w e sig i b) (p+m) t c endAt by
    obtain ⟨m,path⟩ := this
    exact ⟨p+m,path⟩
  apply RunGuardCold.Cost.bindVariable middle
  rintro u d ⟨result,bad,found⟩
  have second := resolveSegEnd b rd.world hc result
  obtain ⟨v,post,matchR⟩ := result.result
  have ready := out.resolved entry.ret post matchR
  have fr : Frame (fun q => Inputs q ∧ ¬ Scratch q) (view c).ram (view d).ram :=
    fun q hp => (ready.frame q hp).trans (out.frame q hp).symm
  have state : StatAt w e sig b i l h u d :=
    ⟨first.trans second,inputs.context.after second fr,result.memory,ready⟩
  obtain ⟨m,last⟩ := finish state bad entry handler
  exact ⟨m,last.weaken fun r => ⟨r.1,d,ready.frame,found,r.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.FamilyFiles.StatData
