import Kernel.Proofs.RunServiceRepost
import Kernel.Proofs.FlowCertNic

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

openEnaInternals

variable {cfg : Ena.Config} {m n : Ram} {s : Kernel.Proofs.Checked.Ena.Step cfg m}
  {k : Nat} {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {t : BusCpu}

theorem ClearCq.words (zero : ClearCq m) (i : Nat) (_ : i < 256) :
    ramReadU32 m (BitVec.ofNat 64 (cqBase i)) = 0 := by
  have bytes : Field m (cqBase i) 4 0 := by
    intro j lt
    have hit : CqPage (BitVec.ofNat 64 (cqBase i + j)) := by
      unfold CqPage Window cqBase
      rw [addr_nat (by omega)]
      omega
    rw [zero _ hit]
    simp [Service.Shadow.octets]
  exact bytes.u32

theorem ClearCq.doorbell (zero : ClearCq m) (cfg : Ena.Config) (d : Ena.Device) :
    let init := beginStep cfg d (NicBar.store m Reg.rxSqDb 32)
    ClearCq (setReg init Reg.rxSqDb sentinel.toNat).ram := by
  intro init
  have bound : Reg.rxSqDb + 4 ≤ barSize := by decide
  exact zero.frame (((store_dma m bound 32).trans (ack_dma init bound)).mono
    fun _ hp => cq_dma hp)

theorem Scheduled.install (a : Scheduled e sig b k x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb 32)
    (zero : ClearCq x.cpu.external) (enabled : Enabled x.nic.dev)
    (queue : x.nic.dev.rx = some {cqBase := 0x1605000, depth := 256, cqId := 1, sqBase := some 0x1606000})
    (pending : x.nic.dev.ctrl.pendingRx = none)
    (backlog : x.nic.dev.ctrl.rxBacklog = [])
    (pool : List (Nat × Array UInt8)) (ids : (pool.map poolId).Nodup)
    (wires : RxPost.Wires pool)
    (installed :
      let init := beginStep x.nic.cfg x.nic.dev t.external.ram
      let ack := setReg init Reg.rxSqDb sentinel.toNat
      handle init ⟨Reg.rxSqDb,32⟩ =
        withCtrl (withQueue ack false (queueState 0 0)) {x.nic.dev.ctrl with rxPool := pool})
    (programmed : Programmed x.nic.cfg x.nic.dev x.cpu.external) :
    ∃ live, Running e sig b (k+1) 0 live (complete e (raiseSignal (sig k) x) t).1 := by
  refine Scheduled.tick (h := 0) (live := []) a bus ?_ (by
    rw [store]
    exact programmed.rxDoor a.armed.events 32)
  have idle : barEvents x.nic.cfg t.external.ram = [⟨Reg.rxSqDb,32⟩] := by
    rw [store]
    exact rx_events a.armed.events (by decide)
  let init := beginStep x.nic.cfg x.nic.dev t.external.ram
  let ack := setReg init Reg.rxSqDb sentinel.toNat
  have same : ack.nic = x.nic.dev := (Service.Shadow.write init (off := Reg.rxSqDb) (by decide) sentinel.toNat).1
  have blank : ClearCq ack.ram := by
    unfold ack init
    rw [store]
    exact zero.doorbell _ _
  have bound : frontier x.nic.dev = 0 := by
    rw [frontier,queue,pending,backlog]
    rfl
  rw [handled,idle,List.foldl_cons,List.foldl_nil]
  dsimp only at installed
  rw [installed]
  refine ⟨Ring.initial _ rfl pending backlog ids wires blank.words,?_,?_⟩
  · exact ⟨(congrArg Ena.Device.resetting same).trans enabled.1,enabled.2⟩
  · rw [← a.count,bound]
    change 0 + x.nic.dev.ctrl.pendingRx.toList.length + x.nic.dev.ctrl.rxBacklog.length = 0
    rw [pending,backlog]
    rfl

end Kernel.Proofs.Direct.RunService
