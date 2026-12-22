import Kernel.Proofs.ConsoleSafetyLog
import Kernel.Spec.Guarantees.BootConsoleStep

namespace Kernel.Proofs.Direct.Console
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {d : Destination} {w : InitialWorld} {e : PlatformEnv}
  {state : TraceStates} {obs : TraceEvents} {i j k n : Nat}
  {report rest batch : List Uart.Write} {u : Uart.Write}

variable {mask : UInt8} {a c : PlatformState} {nextCovered : Prop}

structure Poll (e : PlatformEnv) (a c : PlatformState) (mask : UInt8) : Prop where
  retired : uartStatusPoll a c = true
  port : regRdx a.cpu = Uart.page.base + 5#64
  request : (regRdi a.cpu).toNat % 256 = mask.toNat
  present : e.uartStatus a.stepNum ≠ 0xff
  readyBit : e.uartStatus a.stepNum &&& mask ≠ 0

theorem Poll.ready (h : Poll e (state j) (state (j+1)) mask) (lt : j < n)
    (quiet : Silent obs j n) : uartReadyFor e state obs n mask :=
  ⟨j,lt,h.retired,h.port,h.request,h.present,h.readyBit,quiet⟩

theorem Poll.next (h : Poll e (state j) (state (j+1)) mask) (quiet : (obs j).uartWrites = []) :
    uartReadyFor e state obs (j+1) mask :=
  h.ready (Nat.lt_succ_self _) (.single quiet)

theorem ready_through (h : uartReadyFor e state obs i mask) (lo : i ≤ n)
    (quiet : Silent obs i n) : uartReadyFor e state obs n mask := by
  obtain ⟨j,lt,retired,port,request,present,bit,prev⟩ := h
  exact ⟨j,Nat.lt_of_lt_of_le lt lo,retired,port,request,present,bit,Silent.trans prev quiet⟩

def PreUser (state : TraceStates) (n : Nat) : Prop :=
  ∀ j < n, (state j).cpu.CPL ≠ 3

theorem PreUser.zero : PreUser state 0 := fun _ lt => (Nat.not_lt_zero _ lt).elim

theorem PreUser.succ (h : PreUser state n) (ring : (state n).cpu.CPL = 0) :
    PreUser state (n+1) := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
  · exact h j lt
  · rw [ring]
    decide

theorem PreUser.through (h : PreUser state i)
    (ring : ∀ k, i ≤ k → k < n → (state k).cpu.CPL ≠ 3) : PreUser state n := by
  intro j hj
  rcases Nat.lt_or_ge j i with lt | lo
  · exact h j lt
  · exact ring j lo hj

structure Writer (e : PlatformEnv) (state : TraceStates) (obs : TraceEvents) (n : Nat) : Prop where
  ring : (state n).cpu.CPL = 0
  prior : PreUser state n
  setup : Writes obs n = [] → uartReadyFor e state obs n 0x40
  tx : ∀ u ∈ (obs n).uartWrites, u.transmits = true →
    (obs n).uartWrites = [u] ∧ (state n).cpu.RIP = KernelLinkMap.pinned.uartTxWritePc ∧
    uartReadyFor e state obs n 0x20

theorem Approved.step (h : Approved d w e state obs n)
    (writer : nextCovered → (obs n).uartWrites ≠ [] → Writer e state obs n) :
    BootConsoleStep d w e state obs n nextCovered := by
  refine ⟨?_,?_,fun cov empty ne => (writer cov ne).setup empty,?_⟩
  · intro cov ne
    have g := writer cov ne
    exact ⟨g.ring,fun j hj => g.prior.succ g.ring j (Nat.lt_succ_of_le hj)⟩
  · intro ne
    obtain ⟨j,lt,report,⟨hv,online,count,pc,ring,read,bound,status,cpu,rfl⟩,pre⟩ := h ne
    exact ⟨j,lt,hv,online,count,pc,ring,read,bound,status,cpu,pre⟩
  · intro cov u mem transmits
    exact (writer cov (List.ne_nil_of_mem mem)).tx u mem transmits

def Checked (d : Destination) (w : InitialWorld) (e : PlatformEnv)
    (state : TraceStates) (obs : TraceEvents) (n : Nat) : Prop :=
  (obs n).uartWrites ≠ [] → Writer e state obs n ∧
    ∃ j ≤ n, ∃ report rest, Anchor d w e state obs j report ∧
      report = Writes obs n ++ (obs n).uartWrites ++ rest

theorem Checked.silent (quiet : (obs n).uartWrites = []) : Checked d w e state obs n :=
  fun ne => (ne quiet).elim

theorem Cursor.checked (h : Cursor d w e state obs j n report (batch ++ rest))
    (written : (obs n).uartWrites = batch) (writer : Writer e state obs n) :
    Checked d w e state obs n := by
  intro _
  refine ⟨writer,j,h.past,report,rest,h.anchor,?_⟩
  rw [written,List.append_assoc]
  exact h.suffix

theorem Cursor.checkedEmit (h : Cursor d w e state obs j n report (u :: rest))
    (written : (obs n).uartWrites = [u]) (writer : Writer e state obs n) :
    Checked d w e state obs n :=
  Cursor.checked (batch := [u]) h written writer

theorem Cursor.control (h : Cursor d w e state obs j n report (u :: rest))
    (written : (obs n).uartWrites = [u]) (ctrl : u.transmits = false)
    (ring : (state n).cpu.CPL = 0) (prior : PreUser state n)
    (setup : Writes obs n = [] → uartReadyFor e state obs n 0x40) :
    Checked d w e state obs n := by
  refine h.checkedEmit written ⟨ring,prior,setup,?_⟩
  intro v mem tx
  rw [written,List.mem_singleton] at mem
  rw [mem,ctrl] at tx
  contradiction

theorem Cursor.transmit (h : Cursor d w e state obs j n report (u :: rest))
    (written : (obs n).uartWrites = [u]) (tx : u.transmits = true)
    (ring : (state n).cpu.CPL = 0) (prior : PreUser state n)
    (site : (state n).cpu.RIP = KernelLinkMap.pinned.uartTxWritePc)
    (ready : uartReadyFor e state obs n 0x20) :
    Checked d w e state obs n := by
  refine h.checkedEmit written ⟨ring,prior,?_,?_⟩
  · intro empty
    obtain ⟨tail,first⟩ := h.anchor.first
    have eq := h.suffix
    rw [empty,List.nil_append,first] at eq
    rw [← (List.cons.inj eq).1] at tx
    contradiction
  · intro v mem _
    rw [written,List.mem_singleton] at mem
    exact ⟨mem.symm ▸ written,site,ready⟩

theorem Checked.advance (h : Checked d w e state obs n) (pre : Approved d w e state obs n) :
    Approved d w e state obs (n+1) := by
  by_cases quiet : (obs n).uartWrites = []
  · exact pre.silent quiet
  obtain ⟨_,j,lo,_,_,anchor,expected⟩ := h quiet
  exact Approved.emit anchor lo expected

theorem Approved.checkedStep (h : Approved d w e state obs n)
    (ok : nextCovered → Checked d w e state obs n) : BootConsoleStep d w e state obs n nextCovered :=
  h.step (fun cov ne => (ok cov ne).1)

end Kernel.Proofs.Direct.Console
