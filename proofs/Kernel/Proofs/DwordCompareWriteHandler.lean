import Kernel.Proofs.DwordCompareWritePlan
import Kernel.Proofs.SysTransitionAbi
import Kernel.Proofs.SysTransitionSchedule
import Kernel.Proofs.SlotModelRequest

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.FsRun (Records RuntimeTables)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {i : Fin 16} {s ret v : Addr} {x y z : View} {b c : PlatformState}
  {t : Nat} {m r : Ram}

structure Context (w : InitialWorld) (i : Fin 16) (m : Ram) : Prop where
  data : Direct.UserMap.LayoutWords m
  tree : UserState.Tree m i
  backing : UserRun.SlotBacked m i
  present : Direct.Present m
  tables : RuntimeTables w m
  layout : ColdGuardWrite.LayoutWord m
  pool : Direct.HighCopy.PoolBacked m

structure Invoke (i : Fin 16) (s ret : Addr) (x : View) : Prop where
  call : SysTransition.Caller i ret x
  nr : SysTransition.number x = 1
  sp : x.regs[4] = s+104
  lo : 0x1220040 ≤ s.toNat
  hi : s.toNat+112 ≤ 0x1240000

omit [Kernel.Proofs.NetworkConfig] in
theorem Invoke.area (h : Invoke i s ret x) : CopyArea s := by
  have := h.lo
  have := h.hi
  exact ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Invoke.stack (h : Invoke i s ret x) : Area (s+80) 32 := by
  have := h.lo
  have := h.hi
  have := h.area.top
  exact ⟨by omega,by omega⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Invoke.dispatch (h : Invoke i s ret x) :
    ∃ n, Cert n x (SysTransition.Handler x 1 ret) := by
  obtain ⟨n,run⟩ := SysTransition.ordinary h.call (by rw [h.nr]; decide)
  rw [h.nr] at run
  exact ⟨n,run⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Invoke.pushed (h : Invoke i s ret x) :
    Frame (fun p => Records p ∨ SlotInit.pages i p) x.ram (SysTransition.pushed x) := by
  have := h.call.lo
  have := h.call.hi
  have := h.call.sp
  apply Frame.afterWrite _ _ _ (Frame.refl _) (by omega)
  intro p hp a b
  rcases hp with low|high
  · unfold Records at low
    omega
  have := (BootPT.slot_bounds i).1
  unfold SlotInit.pages Window at high
  omega

omit [Kernel.Proofs.NetworkConfig] in
theorem Context.frame (ctx : Context w i m)
    (fr : Frame (fun p => Records p ∨ SlotInit.pages i p) m r)
    (keep : Direct.HighCert.Backing m r) : Context w i r := by
  have low : Frame Records m r := fr.mono fun _ => .inl
  refine ⟨ctx.data.frame (low.mono ?_),ctx.tree.frame (fr.mono fun _ => .inr),
    fun p hp => keep p (ctx.backing p hp),fun p hp => keep p (ctx.present p hp),
    ctx.tables.frame low,ctx.layout.frame (low.mono ?_),ctx.pool.keep keep⟩
  · intro p hp
    unfold Direct.UserMap.layoutArea Window at hp
    unfold Records
    omega
  intro p hp
  unfold Window at hp
  unfold Records
  omega

structure Entered (w : InitialWorld) (i : Fin 16) (s ret : Addr) (x y : View) : Prop where
  src : Source w i s ret y
  fd : y.regs[6] = SysTransition.saved x 0x248
  buf : y.regs[2] = SysTransition.saved x 0x250
  len : y.regs[1] = SysTransition.saved x 0x258
  bx : y.regs[3] = x.regs[3]
  r15 : y.regs[15] = x.regs[15]

theorem Invoke.arrive (h : Invoke i s ret (view b)) (ctx : Context w i b.cpu.external)
    (a : Arrived w e b (SysTransition.Handler (view b) 1 ret) c) :
    Entered w i s ret (view b) (view c) := by
  obtain ⟨y,q,rel,_⟩ := a.result.2.2.2.2
  have fr : Frame (fun p => Records p ∨ SlotInit.pages i p) b.cpu.external c.cpu.external := by
    refine Frame.trans (m' := y.ram) ?_ (rel.mem.mono ?_)
    · rw [q.mem]; exact h.pushed
    intro p hp
    apply Direct.HighCert.Support.inputs
    exact hp.elim Direct.FsRun.Records.input
      (fun hit => SysTransition.protectedInput _ (.inr (UserState.pages_area i p hit)))
  have now := ctx.frame fr a.keep
  have sp : y.regs[4] = s+80+24 := by
    rw [q.keep 4 (by decide) (by decide),h.sp,BitVec.add_assoc]
    rfl
  have fetch : memLoad y.ram (s+80+24) 64 = ret := by rw [← sp]; exact q.word
  have current : Caller i (s+80) ret (view c) := by
    refine ⟨rel.pc.trans q.pc,by rw [rel.regs,q.keep 7 (by decide) (by decide),h.call.proc],
      by rw [rel.regs,sp],h.stack,?_,h.call.low⟩
    exact (rel.direct.mem.load (n := 64)
      ((h.stack.inside.sub 24 8 (by decide)).mono fun _ => Workspace.input)).trans fetch
  have args := q.args 0
  refine ⟨⟨⟨current,h.area,now.data,now.tree,now.backing,now.present⟩,
    h.lo,now.tables,now.layout,now.pool⟩,?_,?_,?_,?_,?_⟩ <;> rw [rel.regs]
  · exact args.2.1
  · exact args.2.2.1
  · exact args.2.2.2.1
  · exact q.keep 3 (by decide) (by decide)
  exact q.keep 15 (by decide) (by decide)

def freshSP : Addr := 0x123feb0

omit [Kernel.Proofs.NetworkConfig] in
theorem Entered.reply (h : Entered w i freshSP 0x200cae x y)
    (bx : x.regs[3] = Direct.Schedule.stackTF) (stride : x.regs[15] = SlotModel.Schedule.stride i)
    (out : ABI y (freshSP+80) 0x200cae v z) : SysTransition.Reply i z :=
  ⟨out.pc,out.sp,out.bx.trans (h.bx.trans bx),out.r15.trans (h.r15.trans stride)⟩

end Kernel.Proofs.Direct.SlotModel.DwordCompare.Write
