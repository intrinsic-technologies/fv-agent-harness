import Kernel.Proofs.RunSecurityRead

namespace Kernel.Proofs.Direct.UserInstr
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.RunSecurity

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

def Hidden (i : Fin 16) (p : Addr) : Prop :=
  HiddenFromSlot Kernel.Spec.PinnedKernel.pinnedKernel i p ∨ c6iMetalLayout.nicDma.contains p ∨
    (0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨ UartMemory p

def Visible (i : Fin 16) (original m : Ram) : Prop :=
  SameBacking m original ∧ AgreeOutside (Hidden i) m original

def Writable (i : Fin 16) (t : BusCpu) (p : Addr) : Prop :=
  (c6iMetalLayout.slotRange i).contains p ∨ (t.CPL = 0 ∧ TrapFrameBytes c6iMetalLayout p)

structure Post (i : Fin 16) (s : X86.State Ram) (t : BusCpu) : Prop where
  system : SystemRegistersEq s { t with external := t.external.ram }
  masked : t.RFLAGS.extractLsb' 9 1 = s.RFLAGS.extractLsb' 9 1
  control : t.CPL = 3 ∨ (t.CPL = 0 ∧ KernelGate Kernel.Spec.PinnedKernel.pinnedKernel t.RIP)
  frame : Frame (fun p => ¬ Writable i t p) s.external t.external.ram
  reads : extractNewPortReads s.traceEventsRev.length t.traceEventsRev = []
  writes : extractNewPortWrites s.traceEventsRev.length t.traceEventsRev = []
  uart : t.external.writesRev = []
  stores : ∀ x ∈ t.external.storesRev, Writable i t x.1

structure Replay (t u : BusCpu) (original other : Ram) : Prop where
  cpu : { t with external := u.external } = u
  uart : t.external.writesRev = u.external.writesRev
  stores : t.external.storesRev = u.external.storesRev
  bytes : ∀ p, peek original p = peek other p → peek t.external.ram p = peek u.external.ram p

abbrev Alternate (e : PlatformEnv) (a : PlatformState) (st : UInt8) (m : Ram) (u : BusCpu) :=
  letI : Bindings := mkStepBindings e.staticBindings a.tsc
  Uart.instruction { a.cpu with external := m } st = some (.next u)

def Outcome (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  (UserGap e a ∧ ∀ m, Visible i a.cpu.external m → UserGap e (replaceRam a m)) ∨
  ∃ t, BusStep e a t ∧ Post i a.cpu t ∧
    ∀ st m, Visible i a.cpu.external m →
      ∃ u, Alternate e a st m u ∧ Replay t u a.cpu.external m ∧ Post i (replaceRam a m).cpu u

variable {i : Fin 16} {e : PlatformEnv} {a : PlatformState} {w : InitialWorld}
variable {t u : BusCpu} {m n : Ram}

theorem Replay.busAgree {S : Addr → Prop} (h : Replay t u m n) (eq : AgreeOutside S n m) :
    BusAgree S t u :=
  ⟨h.cpu, h.uart, fun p hp => h.bytes p (eq p hp).symm⟩

theorem Visible.mmio (hw : valid w) (back : SameBacking n m)
    (eq : AgreeOutside (MmioMemory w) n m) : Visible i m n := by
  refine ⟨back, fun p hp => eq p ?_⟩
  unfold MmioMemory
  rw [nic_addr hw]
  exact fun hm => hp (.inr (.inr hm))

end Kernel.Proofs.Direct.UserInstr
