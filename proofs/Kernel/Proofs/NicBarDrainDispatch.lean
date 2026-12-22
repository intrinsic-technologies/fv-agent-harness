import Kernel.Proofs.NicBarDrainRound
import Kernel.Proofs.NicBarEmptyPlan

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicBar.Drain
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.World Kernel.Spec.Platform Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees
open Kernel.Spec.Statement Kernel.Proofs.Registry
open EntryRestore.Nic.Link (counter)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {p stop down next : Addr} {op : UInt8} {old : Fin 32}
  {b x y z : PlatformState} {start h i j k d : Nat} {up : Bool}

theorem Loop.afterScan (code : Loop p stop down next op old) (he : EnvValid c6iMetalLayout e)
    (pre : Start w e sig b start p op old h up i x) (bound : h+32 < 0xffffffff)
    (scan : Finished w e sig b start stop op 16 h i x k z) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) k z
      (Round w e sig b start down next op h i x) := by
  obtain ⟨exit,test,dst,sites,check⟩ := code.tail
  obtain ⟨q,level,lo,hi,count,saved,same⟩ := scan.head
  have prev : z.cpu.GPR[old].toNat = h :=
    (congrArg BitVec.toNat (scan.keep _ old.isLt code.keep)).trans pre.oldHead
  have bar := (scan.keep 14 (by decide) (by rcases code.which with rfl|rfl <;> decide)).trans pre.bar
  have room : q+16 < 0xffffffff := by omega
  apply (sites.plan (sig := sig) (i := k) he scan.ready scan.pc prev count scan.status lo room bar).bind
  intro l a sent
  have active : z.nic.dev.resetting = false :=
    (congrArg Ena.Device.resetting scan.same).trans pre.active
  have group : z.nic.dev.ctrl.groups = x.nic.dev.ctrl.groups :=
    congrArg (fun dev => dev.ctrl.groups) scan.same
  have off : z.nic.dev.ctrl.disabled = x.nic.dev.ctrl.disabled :=
    congrArg (fun dev => dev.ctrl.disabled) scan.same
  have out := sent.complete sites saved active (by rw [group,off]; exact pre.groups)
    (scan.credits.trans pre.settled.paid) room
  have free : 5 ∉ [(Ack.srcReg dst).val] := by
    have := sites.dstReg
    simp
    omega
  have bp := (out.keep 5 (by decide) free).trans
    ((scan.keep 5 (by decide) (by rcases code.which with rfl|rfl <;> decide)).trans pre.bp)
  have st : a.cpu.GPR[2] = 1 ∨ a.cpu.GPR[2] = 2 := by rw [out.status]; exact scan.status
  apply (check.plan (i := l) (sig := sig) he out.ready out.pc bp st).weaken
  intro j y jump
  exact code.finish pre scan.toScan lo hi count saved same sites out jump

theorem Loop.plan (code : Loop p stop down next op old) (he : EnvValid c6iMetalLayout e)
    (pre : Start w e sig b start p op old h up i x) (bound : h+32 < 0xffffffff) :
    Resume.Plan e sig (PC.protect (NicAdmin.ReadCheck w e sig)) i x
      (Round w e sig b start down next op h i x) := by
  obtain ⟨_,_,body,budget⟩ := code.scan
  apply (Drain.plan body budget he 16 (by decide) (by decide) (by omega) pre.entry).bind
  intro k z scan
  exact code.afterScan he pre bound scan

theorem Round.disabled (out : Round w e sig b start down next op h i x j y)
    (pre : Start w e sig b start p op old h up i x) (off : DisabledAt (traceWith e sig b) (obsWith e sig b) d i) :
    DisabledAt (traceWith e sig b) (obsWith e sig b) d j :=
  off.through out.edges pre.settled.actual pre.settled.covered

theorem Round.last (out : Round w e sig b start 0x208ed0 0x2093e8 0xc0 h i x j y)
    (pre : Start w e sig b start 0x209331 0xc0 3 h up i x) :
    y.cpu.RIP = 0x208ed0 ∨
      ∃ q, h ≤ q ∧ q ≤ h+16 ∧ Empty.Start q y ∧ Ack.Settled e sig b start q true j y ∧
        Ack.Confirmed e sig b start q j := by
  rcases out.result with fail|⟨q,level,lo,hi,count,saved,rip⟩
  · exact .inl fail
  rcases saved.bit with zero|one
  · exact .inl (rip.trans (ite_eq_left zero))
  have ne : word y ≠ 0 := by rw [one]; decide
  have yes : level = true := by rw [saved.phase,one] <;> decide
  subst level
  exact .inr ⟨q,lo,hi,⟨rip.trans (ite_eq_right ne),
    (out.keep 15 (by decide) (by decide)).trans pre.base,count,
    (out.keep 5 (by decide) (by decide)).trans pre.bp,one⟩,saved,saved.confirmed one⟩

end Kernel.Proofs.Direct.NicBar.Drain
