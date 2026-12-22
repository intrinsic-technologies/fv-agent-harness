import Kernel.Proofs.NicAdminAttribute
import Kernel.Proofs.NicAdminWait
import Kernel.Proofs.NicExecAdminCursor
import Kernel.Proofs.NicBarAenq
import Kernel.Proofs.EntryRestoreStringFlow
import Kernel.Proofs.ColdGuardPagingNicBarPC

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Attr
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry EntryRestore.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {a b c d model : PlatformState} {l i j k : Nat} {p : Addr}

def Outside (w : InitialWorld) (p : Addr) :=
  Resume.StableByte w p ∧ ¬ Window 0x123fe60 40 p

omit [Kernel.Proofs.NetworkConfig] in
theorem Outside.tables (hw : valid w) (hp : BootPT.area p) : Outside w p := by
  refine ⟨Inputs.stable hw (waitTable hp),?_⟩
  unfold BootPT.area at hp
  unfold Window
  omega

structure Entered (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  cursor : RunMac.Cursor w e sig model j c
  ready : NicBar.Ready w e c
  cold : DmaCold.Ready c
  admin : NicBar.AdminRegs c.nic.cfg c.cpu.external
  pages : FlowCert.initialized 32 c.cpu.external
  saved : Saved b.cpu.GPR c.cpu.external
  strings : StringStep b c
  stable : Frame (Outside w) b.cpu.external c.cpu.external
  pc : c.cpu.RIP = 0x2098be
  sp : c.cpu.GPR[4] = 0x123fd60
  bp : c.cpu.GPR[5] = 0x123fe80
  bx : c.cpu.GPR[3] = 0x123fe98
  cmd : c.cpu.GPR[15] = 0x123ff18
  base : c.cpu.GPR[12] = 0xb2d05e00
  keep : KeepsRegs [3,4,5,12,15] b.cpu.GPR c.cpu.GPR
  prologuePath : ∃ i, Span e sig (NicExec.Quiet w e sig) i b j c

theorem prologue (he : EnvValid c6iMetalLayout e) (cur : RunMac.Cursor w e sig model i b)
    (init : NicExec.AdminStart w e sig l a i b) :
    Resume.PlanCost e sig (PC.protect (NicExec.Guarded w e sig)) 10 i b
      (Entered w e sig model b) := by
  obtain ⟨_,_,_,_,hist⟩ := init.history
  have cert := LoaderBoundary.Direction.Checked.NicAdmin.Attr.enter (x := view b)
    init.pc hist.entry.sp hist.entry.rdi hist.entry.rsi
  apply (StringStep.guarded (i := i) (sig := sig) he init.ready.toReady cert.direction).history.weaken
  rintro j c ⟨path,_,str,live,y,out,mt,fr⟩
  have quiet := path.map (Q := NicExec.Quiet w e sig) fun _ _ _ _ _ q => q.1.1
  obtain ⟨cold,cfg,mem⟩ := NicExec.resetThrough quiet init.device
  have silent := (ResetPhase.quiet_span (r := .released) init.device.dev init.ready.dma quiet).2.2.2
  have cursor := cur.through live.cpu.world (path.map fun _ _ _ _ _ q => .quiet q.1) silent
  rw [out.ram] at fr
  have stable : Frame (Outside w) b.cpu.external c.cpu.external :=
    ((frame (view b)).mono fun _ hp => hp.2).trans (fr.mono fun _ hp => hp.1)
  have ready := ready_quiet init.ready live quiet (stable.mono fun _ => Outside.tables live.cpu.world)
  have regs : c.cpu.GPR = y.regs := mt.regs
  refine ⟨cursor,ready,cold,?_,?_,?_,str,stable,mt.pc.trans out.pc,?_,?_,?_,?_,?_,?_,⟨i,quiet⟩⟩
  · rw [cfg]
    exact init.admin.frame (mem.mono fun _ hp => .inr hp.1)
  · intro p hp
    have dma : b.nic.cfg.dma.contains p := by
      rw [init.ready.dma]
      change 0x1600000 ≤ p.toNat ∧ p.toNat < 0x1a00000
      unfold Window at hp
      omega
    exact (mem p (.inl dma)).trans (init.pages p hp)
  · apply (saved (x := view b) hist.entry.ret.read).frame
    refine fr.mono fun _ hp => Inputs.stable live.cpu.world (.inl (.inr (.inl ?_)))
    unfold Window at hp
    omega
  · rw [regs,out.sp]
  · rw [regs,out.bp]
  · rw [regs,out.bx]
  · rw [regs,out.cmd]
  · rw [regs,out.base]
  · rw [regs]; exact out.keep

structure Configured (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (model b : PlatformState) (j : Nat) (c : PlatformState) : Prop where
  cursor : RunMac.Cursor w e sig model j c
  ready : NicBar.Ready w e c
  cold : DmaCold.Ready c
  admin : NicBar.AdminRegs c.nic.cfg c.cpu.external
  events : NicBar.AenqRegs c.nic.cfg c.cpu.external
  strings : StringStep b c
  pc : c.cpu.RIP = 0x2098e2
  sp : c.cpu.GPR[4] = 0x123fd60
  bp : c.cpu.GPR[5] = 0x123fe80
  bx : c.cpu.GPR[3] = 0x123fe98
  cmd : c.cpu.GPR[15] = 0x123ff18
  history : ∃ k d, Entered w e sig model b k d ∧
    Span e sig (NicBar.Checked w e sig) k d j c ∧
    NicBar.Programmed w e d 0x2098e2 (NicBar.programAenq d.cpu.external) j c

theorem Entered.configure (h : Entered w e sig model b k d) (he : EnvValid c6iMetalLayout e) :
    Resume.PlanCost e sig (PC.protect (NicBar.Checked w e sig)) 3 k d
      (Configured w e sig model b) := by
  have reg : (view d).reg 12 = 0xb2d05e00 := h.base
  have p := h.cursor.beginConfig h.ready (.reset h.cold) h.pc
  have p := RunMac.write he p NicBar.ip2098be reg (by unfold NicBar.ConfigWord; decide)
  have p := RunMac.write he p NicBar.ip2098ca reg (by unfold NicBar.ConfigWord; decide)
  have p := RunMac.write he p NicBar.ip2098d6 reg (by unfold NicBar.ConfigWord; decide)
  apply (NicBar.protectCost p h.ready.cpu.free
    (fun eq => NicBar.ip2098be.notExec (h.pc.symm.trans eq))).history.weaken
  rintro j c ⟨path,_,cur,post⟩
  have fr : Frame (Service.Shadow.Rest c.nic.cfg) (NicBar.programAenq d.cpu.external) c.cpu.external :=
    NicBar.restFrame _ post.frame
  have idle : c.nic.dev = DmaCold.device := by rw [post.nic]; exact h.cold.dev
  have str := StringStep.through path (fun _ _ _ _ q => .bar q.1)
  refine ⟨cur,post.ready,⟨idle,?_⟩,NicBar.AdminRegs.frame ?_ fr,
    (NicBar.aenq_regs post.ready.dma _).frame fr,h.strings.trans str,post.pc,
    ?_,?_,?_,?_,k,d,h,path.map (fun _ _ _ _ _ q => q.1),post⟩
  · rw [idle]
    exact DmaCold.armed_iff.mpr post.standby.armed
  · rw [post.nic]
    exact h.admin.programAenq
  · rw [post.regs,h.sp]
  · rw [post.regs,h.bp]
  · rw [post.regs,h.bx]
  · rw [post.regs,h.cmd]

theorem setup (he : EnvValid c6iMetalLayout e) (cur : RunMac.Cursor w e sig model i b)
    (init : NicExec.AdminStart w e sig l a i b) :
    Resume.PlanCost e sig (PC.protect (ReadCheck w e sig)) 13 i b
      (Configured w e sig model b) := by
  refine ((prologue he cur init).map (Q := PC.protect (ReadCheck w e sig))
    (fun _ _ _ _ _ q => ⟨.inl q.1,q.2⟩)).bind (m := 3) ?_
  intro k d post
  exact (post.configure he).map fun _ _ _ _ _ q => ⟨.inr (.inr (.inr q.1)),q.2⟩

end Kernel.Proofs.Direct.NicAdmin.Attr
