import Kernel.Proofs.ProcessOutOpenFollow
import Kernel.Proofs.ProcessOutRenameResolve

namespace Kernel.Proofs.Direct.ProcessOutside.OpenVisit
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Statement Kernel.Spec.Guarantees.Definitions
open SlotModel SlotModel.FsRun SlotModel.FsRun.SysOpen
open Direct.ProcessRun
open SlotModel.FsRun.FamilyFiles (AllowedEntry ResolveInputs resolveInputs stack_ws resolveSegEnd)
open SlotModel.SysTransition (IssuedCall AtDispatchEntry PidStep)
open SlotModel.SysTransition.History (sameMx)
open Registry.PC.Avoid (markOther)
open Direct.LoaderBoundary (AvoidCert)
open NetRun.DenialVisit (LeafCert)
open RunGuardCold.Fresh (SegEnd HistKept)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option pp.structureInstances false

theorem openCheckGuard (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) :
    LeafCert Release 2 ⟨0x203c70,rs,fl,m⟩
      (· = tested rs fl m (memLoad m (fieldAddr i 708) 32) 0x203d4d 0x203c7d) := by
  refine AvoidCert.issue (markOther _ _ Open.ip203c70 rfl sameMx rfl) rfl ?_
    (fun _ => .nil) fun _ => ?_
  · change Inside _ (rs[7] + 708) 4
    rw [proc]
    exact SlotModel.ProcessRun.proc_input i (off := 708) (n := 4) (by decide)
  · change LeafCert Release 1
      ⟨0x203c77,rs,(cmpSpec (memLoad m (rs[7]+708) 32) 0).store fl,m⟩ _
    rw [proc,show entryAddr i + 708 = fieldAddr i 708 from rfl]
    refine AvoidCert.jcc32 (markOther _ _ Open.ip203c77 rfl sameMx rfl)
      0x203d4d 0x203c7d (by decide +kernel) rfl (by decide) rfl ?_
    apply AvoidCert.done
    simp only [StatusFlags.ofRFLAGS_store,cap_zero,beq_iff_eq,tested]

set_option maxHeartbeats 1600000 in
theorem callGuard (rs : Direct.ProcessRun.Regs) (fl : Addr) (m : Ram) (i : Fin 16)
    (proc : rs[7] = entryAddr i) (sp : rs[4] = 0x123ff18)
    (cap : memLoad m (fieldAddr i 708) 32 ≠ 0) :
    LeafCert Release 18 ⟨0x203c70,rs,fl,m⟩ (OpenCall rs m) := by
  apply AvoidCert.bind (k := 16) (openCheckGuard rs fl m i proc)
  rintro _ rfl
  simp only [tested,cap,↓reduceIte]
  slot_avoid_step (markOther _ _ Open.ip203c7d rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack area _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ Open.ip203c7e rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203c81 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack area _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ Open.ip203c83 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack area _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ Open.ip203c85 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack area _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ Open.ip203c87 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack area _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ Open.ip203c89 rfl sameMx rfl) with [sp]
  · slot_guard [sp]
  · exact avoidStack area _ (by decide) (by decide) _
  slot_avoid_step (markOther _ _ Open.ip203c8a rfl sameMx rfl) with
    [sp,Direct.Form.subImm8,Direct.Form.sub_value]
  slot_avoid_step (markOther _ _ Open.ip203c8e rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203c91 rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203c94 rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203c97 rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203c9b rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203c9f rfl sameMx rfl) with [sp]
  slot_avoid_step (markOther _ _ Open.ip203ca4 rfl sameMx rfl) with
    [sp,Direct.Form.imm32X,Direct.Form.assign]
  refine AvoidCert.call (markOther _ _ Open.ip203caa rfl sameMx rfl) 0x203f10 0x203caf
    (by decide +kernel) rfl (by decide) rfl ?_ ?_ ?_
  all_goals try direct_normalize
  · exact stack_ws _ (by decide) (by decide)
  · exact avoidStack area _ (by decide) (by decide) _
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact Frame.refl _ | rfl | simp

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c h : PlatformState} {j n k l t : Nat} {i : Fin 16} {ip : Addr} {x y : View}

variable [Kernel.Proofs.NetworkConfig]

theorem resolveOpen (resolve : ResolvePrefix) (handler : KernelHandler w e sig)
    (entry : AllowedEntry i (view h)) (out : OpenCall (view h).regs (view h).ram (view c))
    (inputs : ResolveInputs w e i c) (kc : KernelState c) (hm : restricted w c.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost t c
      (Resolve.CallResult w e sig t c 0x123fe10 0x203caf) := by
  obtain ⟨cost,pos,walk⟩ := resolve (k := t) (s := 0x123fe10) (ret := 0x203caf)
    handler inputs.ready kc hm out.pc out.sp ⟨by decide,by decide⟩ out.fetch
    (out.proc.trans entry.proc) (by rw [out.buf]; exact ⟨by decide,by decide⟩)
    inputs.layout inputs.tree inputs.back inputs.slot (by rw [out.name]; exact ⟨by decide,by decide⟩)
    (by rw [out.name,out.buf]; decide) out.outputs (by decide) inputs.cwd inputs.parents
  refine ⟨cost,pos,(walk.map (Q := Step) ?_).weaken fun h => h.original⟩
  intro _ _ _ _ _ hit
  exact Guard.update (hit.2.mono fun _ guard => .inr ⟨guard.bounds.1,by have := guard.bounds; omega⟩)

theorem frontPlan (resolve : ResolvePrefix)
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (call : IssuedCall w e sig b j i n ip)
    (pre : Span e sig (PidStep w e sig) (j+1) (traceWith e sig b (j+1)) k a)
    (ent : AtDispatchEntry w e sig b j i ip k a)
    (hist : Span e sig (Registry.PC.Avoid.Step HistKept w e sig) k a l h)
    (fresh : SysTransition.Fresh i (view a) y) (hd : SysTransition.Handler y 4 0x200cae x)
    (mt : Matches x (view h)) (entry : AllowedEntry i (view h))
    (rd : SlotModel.Ready w e h) (kc : KernelState h) (hm : restricted w h.cpu.external) :
    ∃ cost, 0 < cost ∧ Resume.PlanCost e sig Step cost l h (fun t c =>
      SegEnd w e sig b l h t c ∧ restricted w c.cpu.external ∧ SlotModel.HighCert.Ready w e c ∧
      KernelState c ∧ OpenResolved (view h).regs (view h).ram (view c)) := by
  have pc : (view h).pc = 0x203c70 := mt.pc.trans hd.pc
  have handler : KernelHandler w e sig := kernelHandler call.env
  have cert := AvoidCert.atPc pc
    (callGuard (view h).regs (view h).flags (view h).ram i entry.proc entry.sp entry.cap)
  have path := Registry.PC.Avoid.followOther (i := l) input handler rd kc cert (.refl _)
  have front := path.history.map (Q := Step) (fun _ _ _ _ _ hit =>
    Guard.update (hit.1.1.frame.mono fun _ g => .inl (.inr g)))
  obtain ⟨m,full⟩ := RunGuardCold.Cost.bindVariable front
    (S := fun t c => SegEnd w e sig b l h t c ∧ restricted w c.cpu.external ∧
      SlotModel.HighCert.Ready w e c ∧ KernelState c ∧ OpenResolved (view h).regs (view h).ram (view c)) (by
    rintro t c ⟨route,_,post,seg,keep,data,_,z,inv,rel⟩
    have steps := route.map (Q := KernelChecked w e sig) fun _ _ _ _ _ hit => hit.1.1.kernel
    have leaves := route.map (Q := NetRun.DenialVisit.Leaf SlotModel.FsRecovery.Close.ReleaseAll w e sig) (by
      rintro _ _ _ _ _ ⟨⟨log,skip⟩,other⟩
      exact ⟨⟨log.mono subset,skip⟩,other⟩)
    have first := segOfLeaves (b := b) rd.world leaves rd post seg keep data
    have out := inv.transfer rel
    have inputs := resolveInputs src call pre ent hist fresh hd mt entry steps out.frame first.ready
    have hc := steps.fold (fun _ d => restricted w d.cpu.external) hm
      fun _ _ _ _ old _ hit => old.frame (hit.run.frame.mono fun _ hp => .inr (.inr hp))
    obtain ⟨p,_,walk⟩ := resolveOpen (t := t) resolve handler entry out inputs first.kernel hc
    refine ⟨p,walk.weaken ?_⟩
    intro u d result
    have second := resolveSegEnd b rd.world hc result
    obtain ⟨v,done,matchR⟩ := result.result
    exact ⟨first.trans second,result.memory,Paths.pathHighReady inputs.ready second,
      result.kernel,out.resolved entry.ret done matchR⟩)
  exact ⟨18+m,by omega,full⟩

end Kernel.Proofs.Direct.ProcessOutside.OpenVisit
