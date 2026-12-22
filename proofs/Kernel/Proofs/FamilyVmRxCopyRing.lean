import Kernel.Proofs.RunServiceRepost
import Kernel.Proofs.FamilyVmRxCopyArrival

namespace Kernel.Proofs.Direct.RunService
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Proofs.Checked.Ena
open Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.Guarantees
open scoped Service
open Service.Shadow (Upon)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

openEnaInternals

section device
variable {cfg : Ena.Config} {m n : Ram} {s t : Kernel.Proofs.Checked.Ena.Step cfg m} {d : Ena.Device}
  {h lo r i : Nat} {live S : List RxCompletion} {c : RxCompletion} {P : History}

theorem Keeps.stable (k : Keeps S live s.nic) (a : Stable s t) : Keeps S live t.nic := by
  obtain ⟨more,eq⟩ := k
  refine ⟨more,?_⟩
  rw [← eq]
  simp only [waiting,a.pending,a.backlog]

theorem Owned.ioK (start : Owned P h live r (handled cfg d m))
    (keep : Keeps S live (handled cfg d m).nic)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (i : Ena.Input) (safe : IoSafe cfg d m i) :
    ∃ tail, Owned P h (live ++ tail) r (applyBar0Writes cfg d m i) ∧
      Keeps S (live ++ tail) (applyBar0Writes cfg d m i).nic := by
  let u := serviceControl (handled cfg d m) i
  have st : Stable (handled cfg d m) u := (Stable.refl _).control dma i safe.control
  have before : Owned P h live r u := start.stable st
  obtain ⟨eq,tail,ring,kf⟩ := Ring.finishK (s := u) before.ring (keep.stable st) dma i
  have done : Owned P h (live ++ tail) r (finishRx u i) :=
    ⟨ring,Enabled.finish (s := u) before.enabled i,eq.trans before.count⟩
  have st2 := (Stable.refl (finishRx u i)).repair.transmit dma i safe.tx
  have body := done.stable st2
  have k2 : Keeps S (live ++ tail) _ := kf.stable st2
  exact ⟨tail,⟨body.ring,body.enabled,body.count⟩,k2⟩

end device

section run
variable {e : PlatformEnv} {sig : SignalSchedule} {b x : PlatformState} {k h : Nat}
  {live S : List RxCompletion} {c : RxCompletion} {t : BusCpu} {v : BitVec 32}

def TickKeeps (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k h : Nat)
    (live S : List RxCompletion) (x : PlatformState) (t : BusCpu) : Prop :=
  (∃ tail, Ring (Origin e sig b k) h (live ++ tail)
      (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).nic
      (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).ram ∧
    Keeps S (live ++ tail) (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).nic) ∧
  ∃ tail, Running e sig b (k+1) h (live ++ tail) (complete e (raiseSignal (sig k) x) t).1 ∧
    Keeps S (live ++ tail) (complete e (raiseSignal (sig k) x) t).1.nic.dev

def TickJ (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState) (k h : Nat)
    (live S : List RxCompletion) (x : PlatformState) (t : BusCpu) : Prop :=
  (∃ tail, Ring (Origin e sig b k) h (live ++ tail)
      (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).nic
      (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).ram ∧
    Keeps S (live ++ tail) (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).nic) ∧
  ∃ tail, Running e sig b (k+1) h (live ++ tail) (complete e (raiseSignal (sig k) x) t).1 ∧
    Keeps S (live ++ tail) (complete e (raiseSignal (sig k) x) t).1.nic.dev ∧
    ∀ c ∈ live ++ tail ++ waiting (complete e (raiseSignal (sig k) x) t).1.nic.dev,
      produced e sig b k ≤ c.producer →
      Written (Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg
        (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).nic
        (applyBar0Writes x.nic.cfg x.nic.dev t.external.ram (e.nicInput k)).ram
        (e.rxFrames k) (e.nicInput k)).journalRev c

theorem TickJ.keeps (tk : TickJ e sig b k h live S x t) : TickKeeps e sig b k h live S x t := by
  obtain ⟨first,tail,run,keep,_⟩ := tk
  exact ⟨first,tail,run,keep⟩

theorem Scheduled.tickJ (a : Scheduled e sig b k x)
    (step : BusStep e (raiseSignal (sig k) x) t)
    (ready : Owned (Origin e sig b k) h live (produced e sig b k)
      (handled x.nic.cfg x.nic.dev t.external.ram))
    (keep : Keeps S live (handled x.nic.cfg x.nic.dev t.external.ram).nic)
    (programmed : Programmed x.nic.cfg (handled x.nic.cfg x.nic.dev t.external.ram).nic
      (handled x.nic.cfg x.nic.dev t.external.ram).ram) :
    TickJ e sig b k h live S x t := by
  let i := e.nicInput k
  let io := applyBar0Writes x.nic.cfg x.nic.dev t.external.ram i
  let u := Kernel.Proofs.Checked.Ena.deliverAsyncRx x.nic.cfg io.nic io.ram (e.rxFrames k) i
  let y := (complete e (raiseSignal (sig k) x) t).1
  have nxt : Scheduled e sig b (k+1) y := a.next step
  have result : y.nic.dev = u.nic ∧ y.cpu.external = u.ram := by
    dsimp only [y,complete]
    rw [(raised_fields _ _).1,(raised_fields _ _).2.2.1,a.index]
    exact ⟨rfl,rfl⟩
  have post : frontier u.nic = produced e sig b (k+1) := by
    rw [← result.1,nxt.count]
  obtain ⟨first,kept,keep1⟩ := ready.ioK keep a.dma i (ready.safe i programmed)
  obtain ⟨_,second,ring,keep2,wu⟩ := kept.ring.arrivalJ keep1 a.dma kept.count i post
  refine ⟨⟨first,kept.ring,keep1⟩,first ++ second,⟨nxt,?_,?_,?_⟩,?_,?_⟩
  · change Enabled y.nic.dev
    rw [result.1]
    exact kept.enabled.asynchronous _ _ _ _
  · change Ring _ _ _ y.nic.dev y.cpu.external
    rw [result.1,result.2,← List.append_assoc]
    exact ring
  · change Programmed y.nic.cfg y.nic.dev y.cpu.external
    have cfg : y.nic.cfg = x.nic.cfg := by
      change (raiseSignal (sig k) x).nic.cfg = x.nic.cfg
      rw [(raised_fields _ _).1]
    rw [cfg,result.1,result.2]
    exact ready.service a.dma i (e.rxFrames k) programmed
  · change Keeps S (live ++ (first ++ second)) y.nic.dev
    rw [result.1,← List.append_assoc]
    exact keep2
  · intro c hc hl
    change c ∈ live ++ (first ++ second) ++ waiting y.nic.dev at hc
    rw [result.1,← List.append_assoc] at hc
    exact wu c hc hl

theorem Running.stepJ (a : Running e sig b k h live x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (mem : Frame RxRegion x.cpu.external t.external.ram)
    (events : Ordinary (barEvents x.nic.cfg t.external.ram))
    (programmed : Programmed x.nic.cfg (handled x.nic.cfg x.nic.dev t.external.ram).nic
      (handled x.nic.cfg x.nic.dev t.external.ram).ram) :
    TickJ e sig b k h live (live ++ waiting x.nic.dev) x t := by
  have st := ordinary x.nic.dev events
  exact a.toScheduled.tickJ bus (a.ordinaryOwned mem events)
    (Keeps.stable (s := beginStep x.nic.cfg x.nic.dev t.external.ram)
      (Keeps.self live x.nic.dev) st) programmed

theorem Running.repostJ (a : Running e sig b k h (c :: live) x)
    (bus : BusStep e (raiseSignal (sig k) x) t)
    (store : t.external.ram = NicBar.store x.cpu.external Reg.rxSqDb v)
    (word : v.toNat = (h+33)%65536) (desc : Posted x.cpu.external (h+32) c.id) :
    TickJ e sig b k (h+1) live (live ++ waiting x.nic.dev) x t := by
  let init := beginStep x.nic.cfg x.nic.dev (NicBar.store x.cpu.external Reg.rxSqDb v)
  have bound : Reg.rxSqDb + 4 ≤ barSize := by decide
  have cpu := store_dma x.cpu.external bound v
  have pre : Owned (Origin e sig b k) h (c :: live) (produced e sig b k) init :=
    ⟨a.ring.frame (cpu.mono (fun _ => region_dma)),a.enabled,a.toScheduled.count⟩
  have st0 := (Stable.refl init).reg sentinel.toNat bound
  have ack := pre.stable st0
  obtain ⟨data,rd,wire⟩ := desc.dma (cpu.trans (ack_dma init bound))
  have advance := ack.repostK a.dma rd wire
  have small : v.toNat < 65536 := by omega
  have value : v.toNat.toUInt32.toNat = (h+33)%65536 := by
    change v.toNat % 4294967296 = _
    omega
  have hd : handled x.nic.cfg x.nic.dev (NicBar.store x.cpu.external Reg.rxSqDb v) =
      ioNotify (setReg init Reg.rxSqDb sentinel.toNat) false ((h+33)%65536) := by
    rw [handled,rx_events a.armed.events small,List.foldl_cons,List.foldl_nil,
      rx_handle (s := init) a.enabled,value]
  have keepI : Keeps (live ++ waiting x.nic.dev) live (setReg init Reg.rxSqDb sentinel.toNat).nic :=
    Keeps.stable (s := init) (Keeps.self live x.nic.dev) st0
  have ready : Owned (Origin e sig b k) (h+1) live (produced e sig b k)
      (handled x.nic.cfg x.nic.dev t.external.ram) := by
    rw [store,hd]
    exact advance.1
  have keep : Keeps (live ++ waiting x.nic.dev) live (handled x.nic.cfg x.nic.dev t.external.ram).nic := by
    rw [store,hd]
    obtain ⟨more,eq⟩ := keepI
    exact ⟨more,by rw [advance.2]; exact eq⟩
  exact a.toScheduled.tickJ bus ready keep (a.repostProgrammed bus store word desc)

end run

end Kernel.Proofs.Direct.RunService
