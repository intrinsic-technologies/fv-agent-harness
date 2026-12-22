import Kernel.Proofs.UserInstrReplay
import Kernel.Proofs.BootContinuationAttempt
import Kernel.Proofs.UserStateRegion

namespace Kernel.Proofs.Direct.UserRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution RunSecurity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

def BootRegion (w : InitialWorld) (p : Addr) : Prop :=
  DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w p ∧ ¬ MmioMemory w p

def BootOutcome (w : InitialWorld) (i : Fin 16) (e : PlatformEnv) (y : PlatformState) : Prop :=
  letI : Bindings := bindAt e y
  (UserGap e y ∧ ∀ (m : Ram) (older : Events), AgreeOn (DeclaredMemory Kernel.Spec.PinnedKernel.pinnedKernel w) m y.cpu.external →
    BootPair.Tagged {input e y with
      traceEventsRev := y.cpu.traceEventsRev ++ older
      external := {(input e y).external with ram := m}}) ∨
  ∃ v, BusStep e y v ∧ UserInstr.Post i y.cpu v ∧
    ∀ (older : Events) (m : Ram) (st : UInt8), AgreeOn (BootRegion w) m y.cpu.external →
      ∃ u, X86.Machine.step {input e y with
            traceEventsRev := y.cpu.traceEventsRev ++ older
            external := Uart.Bus.mk m st [] []} = some (.next u) ∧
        u = {v with traceEventsRev := v.traceEventsRev ++ older, external := u.external} ∧
        u.external.storesRev = v.external.storesRev ∧ u.external.writesRev = v.external.writesRev ∧
        AgreeOn (BootRegion w) u.external.ram v.external.ram ∧
        AgreeOutside (BootRegion w) u.external.ram m

def Synchronous (i : Fin 16) (e : PlatformEnv) (a : PlatformState) : Prop :=
  letI : Bindings := bindAt e a
  (UserGap e a ∧ ∀ st m es, AgreeOn (UserInstr.ReadSet i) m a.cpu.external →
    UserInstr.StackSupport a.cpu.external m → BootPair.Tagged (UserInstr.perturb (input e a) st m es)) ∨
  ∃ t, BusStep e a t ∧ UserInstr.Post i a.cpu t ∧
    ∀ st m es, AgreeOn (UserInstr.ReadSet i) m a.cpu.external → UserInstr.StackSupport a.cpu.external m →
      ∃ u, X86.Machine.step (UserInstr.perturb (input e a) st m es) = some (.next u) ∧
        UserInstr.ReplayWith es t u a.cpu.external m ∧
        UserInstr.Post i (UserInstr.ramCpu (UserInstr.perturb (input e a) st m es)) u

variable {w : InitialWorld} {i : Fin 16} {e : PlatformEnv} {a : PlatformState} {p : Addr}
  {t : BusCpu} {m n : Ram}

theorem Synchronous.outcome (h : Synchronous i e a) : UserInstr.Outcome i e a := by
  letI : Bindings := bindAt e a
  rcases h with ⟨gap,again⟩ | ⟨t,step,post,again⟩
  · refine .inl ⟨gap,?_⟩
    intro m view
    have before := (userGap_iff_raw e a).mp gap
    have run := again (e.uartStatus a.stepNum) m [] view.agree view.stack
    rw [UserInstr.perturb_nil] at run
    exact (userGap_iff_raw e (replaceRam a m)).mpr ⟨before.1,before.2.1,run⟩
  · refine .inr ⟨t,step,post,?_⟩
    intro st m view
    obtain ⟨u,run,pair,last⟩ := again st m [] view.agree view.stack
    rw [UserInstr.perturb_nil] at run last
    exact ⟨u,run,pair.nil,last⟩

theorem read_boot (hw : valid w) (h : UserInstr.ReadSet i p) : BootRegion w p := by
  refine ⟨h.declared,?_⟩
  unfold MmioMemory
  rw [nic_addr hw]
  exact fun mmio => h.notHidden (.inr (.inr mmio))

theorem trap_boot (hw : valid w) (h : TrapFrameBytes c6iMetalLayout p) : BootRegion w p := by
  change (0x123ffd0 ≤ p.toNat ∧ p.toNat < 0x1240000) ∨
    (0x121ffd0 ≤ p.toNat ∧ p.toNat < 0x1220000) at h
  refine ⟨.inr (.inl ?_),?_⟩
  · change 0x1200000 ≤ p.toNat ∧ p.toNat < 0x1600000
    omega
  · unfold MmioMemory
    rw [nic_addr hw]
    change ¬ ((0xa8000000 ≤ p.toNat ∧ p.toNat < 0xa8002000) ∨
      (0xea600000 ≤ p.toNat ∧ p.toNat < 0xea601000))
    omega

theorem write_boot (hw : valid w) (h : UserInstr.Writable i t p) : BootRegion w p := by
  rcases h with slot | ⟨_,trap⟩
  · exact read_boot (i := i) hw (.inl slot)
  · exact trap_boot hw trap

theorem stack_boot (hw : valid w) (h : AgreeOn (BootRegion w) n m) :
    UserInstr.StackSupport m n := by
  intro p hp
  rw [show peek n p = peek m p from h p (trap_boot hw hp)]
  exact id

theorem Synchronous.boot (hw : valid w) (h : Synchronous i e a) : BootOutcome w i e a := by
  letI : Bindings := bindAt e a
  rcases h with ⟨gap,again⟩ | ⟨v,step,post,again⟩
  · exact .inl ⟨gap,fun m older eq => again (e.uartStatus a.stepNum) m older
      (UserInstr.readSet_of_declared eq) (UserInstr.stack_of_declared eq)⟩
  refine .inr ⟨v,step,post,?_⟩
  intro older m st eq
  obtain ⟨u,run,pair,last⟩ := again st m older (fun p hp => eq p (read_boot hw hp)) (stack_boot hw eq)
  refine ⟨u,run,?_,pair.stores.symm,pair.uart.symm,pair.agree eq,?_⟩
  · rw [← pair.trace]
    exact pair.cpu.symm
  · exact fun p hp => last.frame p (fun write => hp (write_boot hw write))

end Kernel.Proofs.Direct.UserRun
