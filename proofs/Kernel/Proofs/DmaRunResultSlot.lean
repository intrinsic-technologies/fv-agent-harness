import Kernel.Proofs.DmaRunPause
import Kernel.Proofs.DmaRunSlot

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open NetRun.Destroy (Pending NoUserReply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b x y : PlatformState}
  {i j : Nat} {c : DestroyCommand} {off : Nat} {src : BitVec 3} {next : Addr}

theorem Idle.destroy_result (h : Idle (traceWith e sig b) (obsWith e sig b) i)
    (hb : Booted pin w e b) (start : traceWith e sig b i = x) (cover : CoveredPrefix e sig b i)
    (ip : x.cpu.RIP = 0x209e14)
    (tail : (NicBar.Source.reg 0).value (view x) = BitVec.ofNat 32 (c.index + 1))
    (down : ramReadU32 x.cpu.external 0x62a9d8 = 0)
    (ready : Pending c (post x.nic.dev c)) (data : NetRun.Destroy.Bytes c x.cpu.external)
    (result : NicBar.SlotResult w e sig 0x209e16 Reg.aqDb 0 i x j y)
    (logs : KernelReplay e sig b i (j-1))
    (current : LivePoll x.nic.cfg x.nic.dev x.cpu.external) :
    (∃ k, i ≤ k ∧ j = k+1 ∧
      Tx.destroyCommand KernelLinkMap.pinned (traceWith e sig b) (obsWith e sig b) k c.index) ∧
    History (traceWith e sig b) (obsWith e sig b) j ∧
    NoUserReply (traceWith e sig b) (obsWith e sig b) j ∧ x.nic.dev.adminHead ≤ y.nic.dev.adminHead := by
  obtain ⟨k,a,obs,rfl,path,mt,_,edge,slot⟩ := result.last
  obtain ⟨ik,stable,inputs,now⟩ := interruptions hb start cover path logs current
  have normal := stable.map (Q := KernelData) (fun _ _ _ _ _ p => p.1.1)
  obtain ⟨before,same⟩ := h.through hb start cover normal
  obtain ⟨cov,atK,_⟩ := path.traced start cover
  obtain ⟨_,atY,atObs⟩ := edge.actual atK cov
  have pc : a.cpu.RIP = 0x209e14 := mt.pc.trans ip
  have val : (NicBar.Source.reg 0).value (view a) = BitVec.ofNat 32 (c.index + 1) := by
    simp only [NicBar.Source.value,View.reg,mt.regs]
    exact tail
  have flag : ramReadU32 a.cpu.external MacLog.flag = ramReadU32 x.cpu.external MacLog.flag :=
    MacLog.flag_frame fun n => mt.mem _ (.inl (.inl (MacLog.flag_bss n)))
  have read : a.nic.dev.ctrl.readRequest = none := by rw [← atK]; exact before.history.read
  have viewEq := congrArg (fun d => adminView (post d c)) same
  have view : Progress (post x.nic.dev c) (post a.nic.dev c) := ⟨read,fun _ _ => viewEq⟩
  have p : Pending c (post a.nic.dev c) := progress_pending view ready (tail := c.index + 1) rfl
  have wire := data.frame inputs
  have offline := flag.trans down
  have heads : a.nic.dev.adminHead = x.nic.dev.adminHead := by
    have eq := congrArg Ena.Device.adminHead same
    exact eq
  rw [← atK] at pc val offline p wire heads now
  rw [← atK,← atY,← atObs] at slot
  obtain ⟨command,hist,le⟩ := before.history.destroy_slot hb slot pc val offline before.empty p
    wire before.prior now
  rw [atY,heads] at le
  have priv : (traceWith e sig b k).cpu.CPL = 0 := (slot.before.live.atTime 0).priv
  refine ⟨⟨k,ik,rfl,command⟩,hist,before.prior.step ?_,le⟩
  rw [priv]
  intro bad
  contradiction

end Kernel.Proofs.Direct.DmaRun
