import Kernel.Proofs.NicAdminSubmitDma
import Kernel.Proofs.NicAdminRestore
import Kernel.Proofs.FlowCertAdminInputFrame

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Definitions Registry FlowCert
open EntryRestore.Handoff (StringStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c d model : PlatformState} {s a ret : Addr} {h i j : Nat} {cmd : ByteArray}

structure Staged (w : InitialWorld) (e : PlatformEnv) (s a ret : Addr)
    (h : Nat) (cmd : ByteArray) (b d : PlatformState) : Prop where
  ready : NicBar.Ready w e d
  pc : d.cpu.RIP = 0x209dfd
  strings : StringStep b d
  owner : d.cpu.GPR[3] = 1
  sp : d.cpu.GPR[4] = s-(72 : Addr)
  bp : d.cpu.GPR[5] = s-(8 : Addr)
  reply : d.cpu.GPR[12] = b.cpu.GPR[6]
  tag : d.cpu.GPR[13] = bump h
  count : d.cpu.GPR[14] = (b.cpu.GPR[1].setWidth 32).setWidth 64
  limit : d.cpu.GPR[15] = b.cpu.GPR[2]
  keep : Across b.cpu.GPR d.cpu.GPR
  saved : Saved s ret b.cpu.GPR d.cpu.external
  kept : Frame (Kept w s a) b.cpu.external d.cpu.external
  wireBytes : AqBytes d.cpu.external h (wire h cmd)
  data : Frame AdminData b.cpu.external d.cpu.external

theorem Opened.stage (pre : Opened w e s a ret h cmd b c)
    (hs : Slot s) (quiet : FlowCert.AdminQuiet b)
    (entry : Span e sig (PC.protect (NicExec.Guarded w e sig)) i b j c)
    (str : StringStep c d) (out : Posted w e h cmd c d) :
    Staged w e s a ret h cmd b d := by
  obtain ⟨x,start,mt⟩ := pre.witness
  have regs : c.cpu.GPR = x.regs := mt.regs
  have fr := AdminInput.guarded (entry.map (Q := NicExec.Guarded w e sig)
    fun _ _ _ _ _ u => u.1) quiet
  have across : Across b.cpu.GPR c.cpu.GPR := by
    rw [regs]
    exact start.keep.mono (by simp)
  refine ⟨out.ready,out.pc,pre.strings.trans str,?_,?_,?_,?_,?_,?_,?_,
    across.trans (out.keep.mono (by simp)),?_,
    pre.kept.trans (out.stable.mono fun _ hp => hp.1),out.wireBytes,
    (fr.mono fun _ hp => hp.input).trans out.data⟩
  · rw [out.keep 3 (by decide) (by decide),regs,start.owner]
  · rw [out.keep 4 (by decide) (by decide),regs,start.sp]
  · rw [out.keep 5 (by decide) (by decide),regs,start.bp]
  · rw [out.keep 12 (by decide) (by decide),regs]
    exact start.reply
  · rw [out.keep 13 (by decide) (by decide),regs,start.tag]
  · rw [out.keep 14 (by decide) (by decide),regs]
    exact start.count
  · rw [out.keep 15 (by decide) (by decide),regs]
    exact start.limit
  · apply pre.saved.frame hs
    refine out.stable.mono fun p hp => Inputs.stable pre.ready.cpu.world (.inl (.inr (.inl ?_)))
    have room : 0x1220000 ≤ (s-48).toNat ∧ (s-48).toNat+56 ≤ 0x1240000 := by
      rcases hs with rfl | rfl | rfl <;> decide
    unfold Window at hp
    omega

theorem beforeDoorbell (path : Span e sig (PC.protect (PreAq w e sig)) i b j d)
    (ready : NicBar.Ready w e b) (idle : AdminIdle b.nic.dev)
    (cur : RunMac.Cursor w e sig model i b) (hist : NicAdmin.History w e sig model i b)
    (pc : PC.Before (traceWith e sig model) i)
    (regs : NicBar.AdminRegs b.nic.cfg b.cpu.external)
    (events : NicBar.AenqRegs b.nic.cfg b.cpu.external) :
    RunMac.Cursor w e sig model j d ∧ NicAdmin.History w e sig model j d ∧
      PC.Before (traceWith e sig model) j ∧ d.nic.dev = b.nic.dev ∧
      NicBar.AdminRegs d.nic.cfg d.cpu.external ∧ NicBar.AenqRegs d.nic.cfg d.cpu.external ∧
      Span e sig (RunMac.Admin e sig) i b j d := by
  have plain := path.map (Q := PreAq w e sig) fun _ _ _ _ _ p => p.1
  obtain ⟨dev,admin⟩ := idle.preAq plain
  obtain ⟨cfg,bar⟩ := preAqBar plain ready.precise
  obtain ⟨fresh,next⟩ := cur.fresh.admin ready.cpu.world hist admin
  refine ⟨⟨fresh,next.covers,next.state⟩,next,pc.through cur.state cur.covers path,
    dev,?_,?_,admin⟩
  · rw [cfg]; exact regs.frame bar
  · rw [cfg]; exact events.frame bar

end Kernel.Proofs.Direct.NicAdmin.Submit
