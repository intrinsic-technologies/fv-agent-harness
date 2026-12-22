import Kernel.Proofs.NicBarPayloadGuard
import Kernel.Proofs.NicAdminReady

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open Kernel.Spec.Platform Kernel.Spec.World Kernel.Spec.Execution Kernel.Spec.Statement
open EntryRestore.Nic.Link (Tail bit counter increment accepted «masked» Output)
open NicExec (Guarded)
open Kernel.Proofs.Registry
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {x y z : PlatformState} {i j : Nat} {v : View}
  {store join test more stop : Addr} {op : UInt8} {d : BitVec 8}

omit [Kernel.Proofs.NetworkConfig] in
private theorem guardedJump (sites : Tail store join test more stop op d)
    (u : View) (ip : u.pc = join+2+2+3) : PC.Guard 1 u (LoaderBoundary.KeepsDirection u (Output test u.regs u.ram)) := by
  have jump (bs : List UInt8) (delta : Addr)
      (site : PC.Site Site (join+2+2+3) (Form.jump 2 bs delta))
      (target : join+2+2+3+2+delta = test) :
      PC.Guard 1 u (LoaderBoundary.KeepsDirection u (Output test u.regs u.ram)) := by
    refine .issue site ip ?_ (fun _ => .nil) fun _ => ?_
    · change (u.pc+2+delta).toNat < 2^30
      rw [ip,target]
      exact sites.low
    · change PC.Guard 0 {u with pc := u.pc+2+delta} _
      rw [ip,target]
      exact .done ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  exact jump (0xeb :: immBytes 8 0xa8) ((0xa8#8).signExtend 64)
    (payloadSite sites.jump (by decide) (by decide)) sites.target

omit [Kernel.Proofs.NetworkConfig] in
private theorem guardedBump (sites : Tail store join test more stop op d)
    (pc : v.pc = join) (si : v.regs[6] = 0) :
    PC.Guard 4 v (LoaderBoundary.KeepsDirection v (Output test (accepted op v.regs) v.ram)) := by
  apply payloadAt pc
  have bump := payloadSite sites.bump (show 0 < 2 by decide)
    (show (some 0xff : Option UInt8) ≠ some 0x55 by decide)
  refine .issue bump rfl trivial (fun _ => .nil) fun _ => ?_
  let f := (incSpec (StatusFlags.ofRFLAGS v.flags) (v.regs[counter op].setWidth 32)).2.store v.flags
  change PC.Guard 3 ⟨join+2,increment op v.regs,f,v.ram⟩ _
  refine .issue (payloadSite sites.clear (by decide) (by decide)) rfl trivial (fun _ => .nil) fun q => ?_
  let old := (increment op v.regs)[2].setWidth 32
  let g := (xorSpec (oracleBit q.oracle) old old).2.store f
  change PC.Guard 2 ⟨join+2+2,Vector.set (increment op v.regs) 2
    ((xorSpec (oracleBit q.oracle) old old).1.setWidth 64),g,v.ram⟩ _
  rw [Form.xor_self]
  let r := Vector.set (increment op v.regs) 2 0
  change PC.Guard 2 ⟨join+2+2,r,g,v.ram⟩ _
  refine .issue (payloadSite sites.set (by decide) (by decide)) rfl trivial (fun _ => .nil) fun _ => ?_
  change PC.Guard 1 ⟨join+2+2+3,Vector.set r 6 (mergeGPR 8 1 r[6]),g,v.ram⟩ _
  have zero : r[6] = 0 := by simp [r,increment,sites.distinct,si]
  rw [zero,show mergeGPR 8 1 0 = 1 by decide]
  change PC.Guard 1 ⟨join+2+2+3,accepted op v.regs,g,v.ram⟩ _
  apply (guardedJump sites ⟨join+2+2+3,accepted op v.regs,g,v.ram⟩ rfl).weaken
  rintro u ⟨out,df⟩
  have keep : dfBit g = dfBit v.flags := by simp only [g,f,dfBit_store]
  exact ⟨out,df.trans keep⟩

omit [Kernel.Proofs.NetworkConfig] in
private theorem guardedContinue (sites : Tail store join test more stop op d)
    (pc : v.pc = test) (si : v.regs[6] = 1) :
    PC.Guard 2 v (LoaderBoundary.KeepsDirection v (Output more v.regs v.ram)) := by
  apply payloadAt pc
  refine .issue (payloadSite sites.check (by decide) (by decide)) rfl trivial (fun _ => .nil) fun q => ?_
  let b := v.regs[6].setWidth 8
  change PC.Guard 1 ⟨test+3,v.regs,(testSpec (oracleBit q.oracle) b b).store v.flags,v.ram⟩ _
  have branch := payloadSite sites.branch (show 0 < 2 by decide)
    (show (some 0x74 : Option UInt8) ≠ some 0x55 by decide)
  refine .issue branch rfl ?_ (fun _ => .nil) fun _ =>
    .done ⟨⟨?_,rfl,rfl⟩,dfBit_store (testSpec (oracleBit q.oracle) b b) v.flags⟩
  · change _ → (test+3+2+d.signExtend 64).toNat < 2^30
    rw [sites.taken]
    exact fun _ => sites.finalLow
  · change (if condHolds 4 (StatusFlags.ofRFLAGS
        ((testSpec (oracleBit q.oracle) b b).store v.flags)) then
        test+3+2+d.signExtend 64 else test+3+2) = more
    have nz : b ≠ 0 := by rw [show b = 1 from congrArg (fun r : Addr => r.setWidth 8) si]; decide
    simp only [StatusFlags.ofRFLAGS_store,PrepParams.test_je,beq_iff_eq,nz,ite_false,sites.fall]

omit [Kernel.Proofs.NetworkConfig] in
theorem guardedSuccessString (sites : Tail store join test more stop op d)
    (pc : v.pc = join) (si : v.regs[6] = 0) :
    PC.Guard 6 v (LoaderBoundary.KeepsDirection v (Output more (accepted op v.regs) v.ram)) := by
  refine (guardedBump sites pc si).bind (m := 2) ?_
  rintro a ⟨⟨ip,regs,ram⟩,df⟩
  have one : a.regs[6] = 1 := by rw [regs,accepted,Vector.getElem_set_self]
  have done := guardedContinue sites ip one
  apply done.weaken
  rintro u ⟨out,last⟩
  rw [regs,ram] at out
  exact ⟨out,last.trans df⟩

structure AcceptedPayload (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (store join more : Addr) (op : UInt8) (i : Nat) (x : PlatformState) (j : Nat)
    (y : PlatformState) : Prop where
  ready : Ready w e y
  pc : y.cpu.RIP = more
  regs : y.cpu.GPR = accepted op («masked» x.cpu.GPR)
  word : memLoad y.cpu.external 0x123ffa4 32 = bit x.cpu.GPR
  frame : Frame (fun a => Resume.StableByte w a ∧ ¬ Window 0x123ffa4 4 a)
    x.cpu.external y.cpu.external
  path : Span e sig (Guarded w e sig) i x j y
  stored : ∃ k a, k+6 ≤ j ∧ PayloadStore w e sig store join i x k a

theorem acceptPayloadString (sites : Tail store join test more stop op d)
    (he : EnvValid c6iMetalLayout e) (h : Ready w e x)
    (ip : x.cpu.RIP = store) (bp : x.cpu.GPR[5] = 0x123ffd0)
    (si : x.cpu.GPR[6] = 0) :
    Resume.PlanCost e sig (PC.protect (Guarded w e sig)) 8 i x
      (fun j y => StringStep x y ∧ AcceptedPayload w e sig store join more op i x j y) := by
  apply (payloadPlanString (i := i) (sig := sig) sites he h.toReady ip bp).history.bind (m := 6)
  rintro k a ⟨pre,_,headStep,out⟩
  have clear : a.cpu.GPR[6] = 0 := by simp [out.regs,«masked»,si]
  have cert := guardedSuccessString (v := view a) sites out.pc clear
  apply (StringStep.guarded (i := k) (sig := sig) he out.ready cert).history.weaken
  rintro j b ⟨tail,le,tailStep,post,u,⟨pc,regs,ram⟩,mt,stable⟩
  have path := (pre.trans tail).map (Q := Guarded w e sig) (fun _ _ _ _ _ chk => chk.1)
  rw [ram] at stable
  have frame := out.frame.trans (stable.mono fun _ hp => hp.1)
  have tables : Frame BootPT.area x.cpu.external b.cpu.external := by
    apply frame.mono
    intro p hp
    refine ⟨Inputs.stable h.cpu.world (Inputs.tables hp),?_⟩
    unfold BootPT.area at hp
    unfold Window
    omega
  have ready := NicAdmin.ready_quiet h post (path.map fun _ _ _ _ _ step => step.1) tables
  have hit : Inside Inputs 0x123ffa4 4 := by direct_guard []
  have after := stable.load (n := 32) (hit.mono fun _ => Inputs.stable h.cpu.world)
  refine ⟨headStep.trans tailStep,ready,mt.pc.trans pc,?_,after.trans out.read,frame,path,k,a,le,out⟩
  change u.regs = accepted op a.cpu.GPR at regs
  rw [out.regs] at regs
  exact mt.regs.trans regs

end Kernel.Proofs.Direct.NicBar
