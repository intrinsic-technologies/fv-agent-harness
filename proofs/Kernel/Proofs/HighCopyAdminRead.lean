import Kernel.Proofs.NicAdminSubmitPoll
import Kernel.Proofs.ColdGuardPagingNicSamplePC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit.Reply
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry
open EntryRestore.Handoff (StringStep)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y z : PlatformState} {pc next s dst : Addr} {h n i j : Nat}
  {r : BitVec 5} {disp : BitVec 32} {am : AddrMode} {code : List UInt8}

def word (h n : Nat) (x : PlatformState) :=
  memLoad x.cpu.external (bump (slot h) + bump n) 64

structure Step (w : InitialWorld) (e : PlatformEnv) (h : Nat)
    (x y : PlatformState) : Prop where
  ready : NicBar.Ready w e y
  strings : StringStep x y
  answer : DmaRun.Answer h y.nic.dev y.cpu.external
  acq : Frame DmaRun.AcqArea x.cpu.external y.cpu.external
  poll : DmaRun.PollReady y.nic.cfg y.nic.dev y.cpu.external

theorem Step.word_eq (step : Step w e h x y) (bound : n+8 ≤ 64) :
    word h n y = word h n x := step.acq.load (n := 64) (DmaRun.acq_inside h n 8 bound)

theorem Step.trans (pre : Step w e h b x) (post : Step w e h x y) :
    Step w e h b y :=
  ⟨post.ready,pre.strings.trans post.strings,post.answer,pre.acq.trans post.acq,post.poll⟩

structure Read (w : InitialWorld) (e : PlatformEnv) (h n : Nat) (r : BitVec 5)
    (next : Addr) (x y : PlatformState) : Prop extends Step w e h x y where
  pc : y.cpu.RIP = next
  value : (view y).reg r = word h n x
  keep : KeepsRegs [r.toNat] x.cpu.GPR y.cpu.GPR
  frame : Frame (Resume.StableByte w) x.cpu.external y.cpu.external

theorem readResult (ready : NicBar.Ready w e x)
    (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (out : LoadResult w e sig pc (load code 8 64 r am) i x j y)
    (addr : (view x).ea am 8 = bump (slot h)+bump n) (bound : n+8 ≤ 64) :
    Read w e h n r (pc+8) x y := by
  obtain ⟨k,a,o,_,pauses,mt,_,wit⟩ := out.last
  have pre := pollSpan (w := w) ready.dma
    (pauses.map fun _ _ _ _ _ irq => .inr (.inl irq))
  obtain ⟨prior,fr⟩ := ans.through ready.dma pre poll
  obtain ⟨cfg,now⟩ := poll.through ready.dma pre
  have hit : PollEdge w e sig k a y o := .inr (.inr ⟨_,_,wit⟩)
  obtain ⟨st,_,ahead⟩ := now.step cfg wit.edge (hit.acq cfg) wit.retired
  obtain ⟨after,last⟩ := prior.step st
  have regs : (view y).regs = (view a).put r
      ((memLoad a.cpu.external ((view a).ea am 8) 64).setWidth 64) := wit.result.regs
  rw [SlotModel.NetRun.Rx.sameAddress mt,addr,BitVec.setWidth_eq,
    fr.load (n := 64) (DmaRun.acq_inside h n 8 bound),View.put,mt.regs] at regs
  refine ⟨⟨ready_load ready out,StringStep.load out (fun _ _ => rfl),after,fr.trans last,ahead⟩,
    wit.result.pc.trans (congrArg (fun ip : Addr => ip + 8) wit.ip),?_,?_,out.frame⟩
  · rw [View.reg,regs]
    simp [word]
  · change KeepsRegs [r.toNat] (view x).regs (view y).regs
    rw [regs]
    intro k hk diff
    simp at diff
    simp [Ne.symm diff]

abbrev address (disp : BitVec 32) : AddrMode := .sib 7 (some 0) 0 (.d32 disp)

omit [Kernel.Proofs.NetworkConfig] in
theorem acqAddress (hh : h < 13) (ax : x.cpu.GPR[0] = bump (h*64))
    (di : x.cpu.GPR[7] = 0x1601000) (delta : disp.signExtend 64 = 0x1000 + bump n) :
    (view x).ea (address disp) 8 = bump (slot h)+bump n := by
  have base : 0x1601000#64 + bump (h*64) + 0x1000#64 = bump (slot h) := by
    have all : ∀ k : Fin 13, 0x1601000#64 + bump (k.val*64) + 0x1000#64 =
        bump (slot k.val) := by decide +kernel
    exact all ⟨h,hh⟩
  change (view x).regs[0] = bump (h*64) at ax
  change (view x).regs[7] = 0x1601000 at di
  change (view x).regs[7] + ((view x).regs[0] <<< (0 : Nat)) + disp.signExtend 64 = _
  rw [di,ax,BitVec.shiftLeft_zero,delta,← BitVec.add_assoc]
  exact congrArg (fun q => q + bump n) base

theorem read (site : LoadSite pc (load code 8 64 r (address disp)))
    (no : pc ≠ KernelLinkMap.pinned.execCloexecPc)
    (delta : disp.signExtend 64 = 0x1000 + bump n) (bound : n+8 ≤ 64)
    (he : EnvValid c6iMetalLayout e) (ready : NicBar.Ready w e x)
    (ans : DmaRun.Answer h x.nic.dev x.cpu.external)
    (poll : DmaRun.PollReady x.nic.cfg x.nic.dev x.cpu.external)
    (ip : x.cpu.RIP = pc) (hh : h < 13) (ax : x.cpu.GPR[0] = bump (h*64))
    (di : x.cpu.GPR[7] = 0x1601000) :
    Resume.PlanCost e sig (PC.protect (PollEdge w e sig)) 1 i x
      (fun _ => Read w e h n r (pc+8) x) := by
  have addr := acqAddress hh ax di delta
  have guard : Inside FlowCert.Dma ((view x).ea (address disp) 8) 8 := by
    rw [addr]
    exact (DmaRun.acq_inside h n 8 bound).mono DmaRun.acq_dma
  have path := site.planPC (sig := sig) (i := i) he ready.toReady ready.dmaBacked ip guard no
  exact (path.map (Q := PC.protect (PollEdge w e sig))
    (fun _ _ _ _ _ chk => ⟨.inr chk.1,chk.2⟩)).weaken fun out =>
      readResult ready ans poll out addr bound

end Kernel.Proofs.Direct.NicAdmin.Submit.Reply
