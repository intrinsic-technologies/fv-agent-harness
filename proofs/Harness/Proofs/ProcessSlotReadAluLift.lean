import Harness.Proofs.ProcessSlotReadAluSpec
import Harness.Proofs.ProcessSlotStore
import Kernel.Proofs.ReadAluBase

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Harness.Proofs.ProcessSlotTransport.ReadAlu
open X86 X86.Machine X86.Helpers X86Proofs
open X86.UserProcess (codeRange)
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.Execution Kernel.Spec.World
open Kernel.Spec.Guarantees.ProcessView (User UserStep)
open Kernel.Proofs.Direct (pin input bindAt BusCpu)
open Kernel.Proofs.Direct.UserStepBus (viewOf)
open JobChannel.Startup
open scoped JobChannel.Startup.Virtual X86.Machine.Hardware

variable {home : Window.Home} {live : Window.Present}
  {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {b : PlatformState}
  {j : Nat} {p : Fin 16} {s t : Virtual.Cpu home live} {known : Nat → Bool}
  {am : AddrMode} {len count : Nat} {bytes : List UInt8}

theorem reg {σ τ : Type} [PhysicalMemory σ] [PhysicalMemory τ]
    {a : X86.State σ} {u : X86.State τ} (h : RegAgree known a u)
    (r : BitVec 5) (hr : r.toNat < 16) {n : Nat} :
    (Operand.reg r : Operand n).read a = (Operand.reg r : Operand n).read u := by
  have g := h.gpr ⟨r.toNat,hr⟩
  unfold Operand.read
  simp only [gprIndex, Fin.getElem_fin]
  rw [g]

def Writes (eff : Effect) : Prop :=
  (∀ w ∈ eff.writes, SimpleWrite w) ∧ (∀ w ∈ eff.writes, w.component.isMem = false)

theorem noWrites {eff : Effect} (h : eff.writes = []) : Writes eff := by
  simp [Writes,h]

theorem single {eff : Effect} {r : BitVec 5} {v : BitVec 64}
    (h : eff.writes = [⟨(Operand.reg r : Operand 64), v⟩]) (hr : r.toNat < 16) :
    Writes eff := by
  unfold Writes
  rw [h]
  refine ⟨?_,?_⟩ <;> intro w m <;> simp only [List.mem_singleton] at m <;> subst m
  · exact ⟨rfl, hr⟩
  · rfl

def Physical (p : Fin 16) (known : Nat → Bool) (s : Virtual.Cpu home live)
    (am : AddrMode) (len count : Nat) (bytes : List UInt8) (eff : Effect) : Prop :=
  ∀ (inst : Bindings) (u : BusCpu),
    let z := viewOf (slotSpace p live) u
    RegAgree known s z →
    (∀ n, n/8 = count →
      (Operand.mem (am.addr s (offsetBy s.RIP len)) : Operand n).read s =
      (Operand.mem (am.addr z (offsetBy s.RIP len)) : Operand n).read z) →
    @Kernel.Proofs.Direct.UserStepBus.ReadAlu.Run inst live p u (slotSpace p live) am len count bytes eff

theorem ofPhysical [guest : Bindings] (span : SlotSpan) {eff : Virtual.Cpu home live → Effect}
    (gRun : StepEffect (DataLoadPre s.RIP (fun u => am.addr u (offsetBy s.RIP len)) count)
      (codeRange s.RIP bytes) eff)
    (busRun : Physical p known s am len count bytes (eff s))
    (writes : Writes (eff s)) :
    Step (guest := guest) w e sig b j p s t known am len count bytes (eff s) := by
  intro boot cov user step event clear root mapped ready agree code pre gstep
  let x := steppedWith e sig b j
  obtain ⟨armedIn,h⟩ := armedAt (live := live) boot cov user event clear mapped
  have ax : Agree p known s x := agree.raise (sig j)
  have rb : RegAgree known s (input e x) := ax.regs.bus (e.uartStatus x.stepNum)
  have gready := (Harness.Proofs.SpecBridge.Controller.slotReadyToStep_iff s).mp ready
  obtain ⟨t',gst',-,ghold⟩ := gRun s gready (codeIn_guest code) pre
  have tt : t' = t := by
    have := gst'.symm.trans gstep
    simp only [Option.some.injEq, X86.Machine.StepResult.next.injEq] at this
    exact this
  subst tt
  let lin := am.addr s (offsetBy s.RIP len)
  have mem : ∀ k < count, Window.IsMapped live (lin.toNat + k) := pre.read.mem.1
  have trans := span p (a := lin) mem
  have linP : am.addrAt (input e x) len = lin := by
    show am.addr (input e x) (BitVec.add (input e x).RIP (BitVec.ofNat 64 len)) = lin
    rw [← rb.rip]
    exact (rb.addr am _).symm
  let z := viewOf (slotSpace p live) (input e x)
  have rz : RegAgree known s z := ⟨rb.rip, rb.gpr, rb.flags, rb.xmm, rb.mxcsr⟩
  have same : ∀ n, n/8 = count →
      (Operand.mem (am.addr s (offsetBy s.RIP len)) : Operand n).read s =
      (Operand.mem (am.addr z (offsetBy s.RIP len)) : Operand n).read z := by
    intro n hn
    rw [← rz.addr]
    change memLoad s.external lin n = memLoad z.external lin n
    apply memLoad_congr
    intro k hk
    rw [hn] at hk
    have m := mem k hk
    have g := ax.bytes _ m
    have small : lin.toNat + k < 2^64 := by
      have := m.2.1
      unfold Window.startVA Window.extent at this
      omega
    have ofn : BitVec.ofNat 64 (lin.toNat + k) = lin + BitVec.ofNat 64 k := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega : k < 2^64), Nat.mod_eq_of_lt small]
    rw [ofn] at g
    show PhysicalMemory.read s.external (lin + BitVec.ofNat 64 k) =
      ((slotSpace p live).vaToPa (lin + BitVec.ofNat 64 k)).bind
        (fun pa => (input e x).external.ram[pa]?)
    rw [g, trans k hk]
    rfl
  have backed := Kernel.Proofs.Direct.ProcessBoundary.backed boot (cov.mono (Nat.le_succ j)) user
  obtain ⟨u,bus,armedOut,hold⟩ := busRun (bindAt e x) (input e x) rz same armedIn
    (by
      intro q hq
      show (PhysicalMemory.read (raiseSignal (sig j) (traceWith e sig b j)).cpu.external q).isSome = true
      rw [raise_external]
      exact backed q hq)
    (by split
        · exact h.ssCode
        · show x.cpu.DS.is_code.isSome = true
          rw [h.segments.dsRole.code]; rfl)
    (by split
        · exact h.ssData
        · show x.cpu.DS.is_64bit_mode_data_segment.isSome = true
          rw [h.segments.dsRole.data]; rfl)
    (by split
        · show x.cpu.SS.is_stack.isSome = true
          rw [h.roles.stack]; rfl
        · show x.cpu.DS.is_stack.isSome = true
          rw [h.segments.dsRole.stack]; rfl)
    (by rw [← rb.rip]; exact codeIn_bus (st := e.uartStatus x.stepNum) ax code)
    (by rw [linP]; exact mem)
    (by rw [linP]; exact trans)
  exact stepOfBus bus armedOut hold ghold writes.1 writes.2 boot cov user step root mapped agree

end Harness.Proofs.ProcessSlotTransport.ReadAlu
