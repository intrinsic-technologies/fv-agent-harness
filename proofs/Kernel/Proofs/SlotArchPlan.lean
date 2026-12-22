import Kernel.Proofs.SlotArchBase
import Kernel.Proofs.SlotArchRoute
import Kernel.Proofs.AssemblyVisitSeek

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.RunGuardCold.SysArch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (OutsideTF procTF_nat)
open SlotModel.SysTransition (IssuedCall OutsideCall PidStep)
open SlotModel.SysArch (Good Bad)
open SlotModel.SysTransition.Driver.Framed (Prefix)
open Assembly (Here)
open Assembly.Slice (CheckedTick LaterUser UserResources)
open NetRun.DenialVisit (PhysicalEntry PhysicalTick VisitInvariant DebugProtection guardedUpdatePlan
  baseCheck baseUpdate prefixVisitEffects)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i v : Fin 16} {ip : Addr} {o : StepObs}

def ArchPhys (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) : Check :=
  fun k a c o => Prefix w e sig k a c o ∨ NetRun.Audited (Schedule.BaseStep w e sig) k a c o

theorem ArchPhys.arch (t : ArchPhys w e sig k a c o) : ArchStep w e sig k a c o :=
  t.elim (fun p => p.elim (fun g => .inl (.inl g.1.1)) (fun s => .inl (.inr s.1.1.1)))
    (fun q => .inr q.logged)

omit [Kernel.Proofs.NetworkConfig] in
theorem roleKeep {m m' : Ram} (fr : Frame (OuterKeep i) m m') :
    Frame Direct.ProcessRun.RoleBytes m m' := by
  apply fr.mono
  rintro p ⟨u,hp⟩
  have inp : Inputs p := SlotModel.SysTransition.GuardBytes.input (.inr ⟨u,hp⟩)
  have := i.isLt
  have := u.isLt
  unfold Window at hp
  refine outer_of inp ?_ (by omega) (by omega)
  unfold OutsideCall OutsideTF Window
  rw [procTF_nat]
  omega

theorem acceptedPhys (h : IssuedCall w e sig b j i n ip)
    (nr : regRax (traceWith e sig b j).cpu = 21) (good : Good (traceWith e sig b) j) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig (ArchPhys w e sig) cost (j+1)
      (traceWith e sig b (j+1)) (AtAnswer w e sig b j i ip) := by
  obtain ⟨c0,_,first⟩ := h.entryDriverChecked
  refine ⟨c0+(204+(1+18)),by omega,?_⟩
  apply (first.history.map (Q := ArchPhys w e sig) fun _ _ _ _ _ hit => .inl (.inl hit)).bind
  rintro k a ⟨pre0,_,src⟩
  have pre := pre0.map (Q := PidStep w e sig) fun _ _ _ _ _ hit => Or.inl hit.1.1
  have plan := SlotModel.SysTransition.Driver.Framed.follow (k := k) (sig := sig) h.env
    src.selected (SlotModel.SysArch.Framed.acceptedToBase src.origin nr good) (.refl _)
  apply (plan.history.map (Q := ArchPhys w e sig) fun _ _ _ _ _ hit => .inl (.inr hit)).bind
  rintro t d ⟨path0,hi,sel,keep,data,z,out,mt⟩
  have path := SlotModel.SysTransition.Driver.Framed.Step.path path0
  have tb := out
  obtain ⟨u,t',route,atBase,args⟩ := out
  have loc : Schedule.BaseAt d false t'.regs[7] := args.at_site (.prctl _) atBase.low mt
  apply ((Schedule.startBaseAudited (sig := sig) (k := t) (Schedule.basedSegments false _) h.env
    sel.ready sel.kernel loc (data.ordinary src.data)).history.map
    (Q := ArchPhys w e sig) fun _ _ _ _ _ hit => .inr hit).bind
  rintro l c ⟨wrote0,len,post⟩
  have wrote : Span e sig (CheckedTick w e sig b) t d l c :=
    wrote0.map fun _ _ _ _ edge q => ArchStep.checked (.inr q.logged) edge b
  have wr : AtWrite w e sig b j i ip l c :=
    ⟨k,a,t,d,z,t'.regs[7],src,pre,path,hi,sel,keep,data,tb,mt,wrote,len,post⟩
  have sel' := Schedule.Selected.based sel post
  have base := args
  have regs : (view c).regs = z.regs := post.regs.trans mt.regs
  have pc : (view c).pc = 0x207530 := by
    have dpc : d.cpu.RIP = 0x20752e := mt.pc.trans base.pc
    change c.cpu.RIP = _
    rw [post.pc,dpc]
    rfl
  have fr : Frame Inputs z.ram (view c).ram := fun p hp =>
    (post.stable p (Direct.Inputs.stable sel.ready.world hp)).trans (mt.mem p hp)
  have plan2 := SlotModel.SysTransition.Driver.Framed.follow (k := l) (sig := sig) h.env sel'
    (SlotModel.SysArch.Framed.replyAt src.origin tb regs pc fr) (.refl _)
  apply (plan2.history.map (Q := ArchPhys w e sig) fun _ _ _ _ _ hit => .inl (.inr hit)).weaken
  rintro q f ⟨path2,hi2,selF,keep2,data2,y,ans,my⟩
  exact ⟨l,c,wr,SlotModel.SysTransition.Driver.Framed.Step.path path2,hi2,selF,keep2,data2,y,ans,my⟩

theorem archPhysPlan {V : Resume.Post} (entry : PhysicalEntry VisitInvariant w e sig b j v)
    (db : DebugProtection w e sig b)
    (path : Resume.PlanCost e sig (ArchPhys w e sig) n (j+1) (traceWith e sig b (j+1)) V) :
    Resume.PlanCost e sig (PhysicalTick VisitInvariant w e sig b) n (j+1)
      (traceWith e sig b (j+1)) V := by
  have hb := entry.here.boot
  have chk := (entry.log.user entry.src.user.cpu.ready.slot.user.cpl).1
  obtain ⟨dev,reg⟩ := entry.src.user.system.device.covered hb chk
    entry.here.covered entry.src.registered
  refine guardedUpdatePlan hb entry.here.covered dev reg entry.balance entry.calibrated
    entry.current.1 path ?_ ?_
  · intro k a c o edge hit
    rcases hit with pre | base
    · have p := Prefix.passive (b := b) hb.1 pre
      exact ⟨p.2.1,p.1⟩
    · exact baseCheck hb.1 edge base
  · intro k _ _ edge hit
    rcases hit with pre | base
    · exact (prefixVisitEffects hb db edge pre).update
    · exact baseUpdate hb edge base

end Kernel.Proofs.Direct.RunGuardCold.SysArch
