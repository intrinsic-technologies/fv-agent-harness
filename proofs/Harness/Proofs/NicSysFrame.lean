import Harness.Proofs.FdConfinement
import Harness.Proofs.NicSysTrace

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace JobChannel.HTTPS.Agent.Low.NicSys
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
variable {s t : Cpu} {root a x : BitVec 64} {m : Uart.Bus} {n : Nat}
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
variable {p q : Word} {r : KernelRun} {bs : List UInt8} {i : Nat}
open Device
variable {k : Nat} {v : BitVec n} {bus : Device.Bus}

open Pipes Loop

open Kernel.Spec.PacketFilter
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow Protected StackPart)
variable {l u : Nat} {sp ret w : Word} {P Q : Word → Prop}

open Channel

def Tables (x : Word) := 0x20d210 ≤ x.toNat ∧ x.toNat < 0x4292e0
def SameBytes (r : KernelRun) (k l : Nat) (a n : Nat) :=
  ∀ x : Word, a ≤ x.toNat → x.toNat < a + n → (M r l)[x]? = (M r k)[x]?
def Quiet (r : KernelRun) (k l : Nat) := ∀ j, k ≤ j → j < l → NoIssue r j

structure Confinement (r : KernelRun) (k l : Nat) : Prop where
  procs : SameBytes r k l 0x20d210 0x3900
  ofiles : SameBytes r k l 0x211d60 0xc00
  pipes : SameBytes r k l 0x212960 0x10180
  inodes : SameBytes r k l 0x222ae0 0x206800
  descriptors : ∀ s j, fdOfile (M r l) s j = fdOfile (M r k) s j ∧
    fdFlags (M r l) s j = fdFlags (M r k) s j
  capabilities : ∀ s : Fin 16, ∀ off : Nat, off = 0x2c0 ∨ off = 0x2c4 ∨ off = 0x2c8 →
    D r l (Roles.procAddr s + BitVec.ofNat 64 off) 32 =
    D r k (Roles.procAddr s + BitVec.ofNat 64 off) 32
  confined : ConfinedFds (M r k) → ConfinedFds (M r l)
  stationary : ∀ j, k ≤ j → j < l → ∀ d, Stationary r j d
  journals : ∀ b i j : Nat, b+i = k → b+j = l → Frames r b i →
    Frames r b j ∧ (∀ t, i ≤ t → t < j → Idle r b t) ∧ (Quiet r k l → Waits r b i j)

theorem Trace.confinement (fl : Trace r k l P) (o : Ordinary r)
    (apart : ∀ x, Tables x → ¬ P x) : Confinement r k l := by
  have same (x : Word) (bd : Tables x) := fl.frame o (x := x) (.inl (by unfold Tables at bd; omega)) (apart x bd)
  have load (a : Word) (n : Nat) (lo : 0x20d210 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x4292e0) :
      D r l a n = D r k a n := fl.load o _ _ (by omega) (fun x hx => apart x (by unfold fields at hx; unfold Tables; omega))
  have desc (s : Fin 16) (j : Fin 32) :
      fdOfile (M r l) s j = fdOfile (M r k) s j ∧ fdFlags (M r l) s j = fdFlags (M r k) s j := by
    have ⟨lo,hi⟩ := fdAddr_bounds s j
    have ha : (fdAddr s j + 2).toNat = (fdAddr s j).toNat + 2 :=
      small_add (a := fdAddr s j) (i := 2) (by omega)
    unfold fdFlags fdOfile
    rw [fdFlagsAddr_eq]
    exact ⟨congrArg BitVec.toNat (load _ 16 lo (by omega)),load _ 8 (by omega) (by omega)⟩
  have stay (j : Nat) (jlo : k ≤ j) (jhi : j < l) (e : Harness.Pipe) : Stationary r j e := by
    have bp := pipeAddr_bounds (bootPipe e)
    rw [pipeAddr_bootPipe e] at bp
    have bd := baseLow e
    have hPipe (y : Word) (hy : (Pipes.base e).toNat ≤ y.toNat ∧ y.toNat < (Pipes.base e).toNat + 4120) :
        (r.state (j + 1)).cpu.external[y]? = (r.state j).cpu.external[y]? :=
      fl.tick o jlo jhi (.inl (by omega)) (apart y (by unfold Tables; omega))
    have hWord (off0 : Nat) (ho : off0 + 4 ≤ 4120) :
        ramReadU32 (r.state (j + 1)).cpu.external (Pipes.base e + BitVec.ofNat 64 off0) =
        ramReadU32 (r.state j).cpu.external (Pipes.base e + BitVec.ofNat 64 off0) := by
      apply word_congr
      intro b hb
      have hadd : Pipes.base e + BitVec.ofNat 64 off0 + BitVec.ofNat 64 b =
          Pipes.base e + BitVec.ofNat 64 (off0 + b) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [hadd]
      have addr := small_add (a := Pipes.base e) (i := off0 + b) (by omega)
      exact congrArg (fun o : Option UInt8 => o.getD 0) (hPipe _ ⟨by omega, by omega⟩)
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hWord 0 (by decide)
      rw [BitVec.add_zero] at h0
      exact congrArg (fun w : UInt32 => w == 1) h0
    · exact congrArg UInt32.toNat (hWord 16 (by decide))
    · intro idx hidx
      have addr := Pipes.cellVal e hidx
      unfold Harness.chunkMax at hidx
      exact congrArg (fun o : Option UInt8 => o.getD 0) (hPipe (Pipes.cell e idx) ⟨by omega, by omega⟩)
  refine ⟨?_,?_,?_,?_,desc,?_,?_,stay,?_⟩
  · exact fun x lo hi => same x ⟨lo,by omega⟩
  · exact fun x lo hi => same x ⟨by omega,by omega⟩
  · exact fun x lo hi => same x ⟨by omega,by omega⟩
  · exact fun x lo hi => same x ⟨by omega,by omega⟩
  · intro s off hoff
    have hv := Dispatch.procAddr_val s
    have hs := s.isLt
    have ha := small_add (a := Roles.procAddr s) (i := off) (by omega)
    exact load _ _ (by omega) (by omega)
  · intro h s j d wr hfd
    rw [(desc s j).2]
    exact h s j d wr ((desc s j).1.symm.trans hfd)
  · intro b i j start finish frames
    have walk (v : Nat) (lo : i ≤ v) (hi : v ≤ j) :
        Frames r b v ∧ (∀ t, i ≤ t → t < v → Idle r b t) := by
      induction lo with
      | refl => exact ⟨frames,by intros; omega⟩
      | @step t ht ih =>
        obtain ⟨ok,beforeStep⟩ := ih (by omega)
        have hit : i ≤ t := ht
        have idle := Idle.of_all ok (stay (b+t) (by omega) (by omega))
        refine ⟨idle.advance ok,?_⟩
        intro u hu lt
        by_cases e : u = t
        · exact e.symm ▸ idle
        exact beforeStep u hu (by omega)
    have le := fl.order
    obtain ⟨ok,idle⟩ := walk j (by omega) (Nat.le_refl _)
    exact ⟨ok,idle,fun q => ⟨by omega,ok,idle,fun t _ _ => q (b+t) (by omega) (by omega)⟩⟩

variable {baseTime first last : Nat}

theorem Confinement.pipeRecords (cf : Confinement r k l)
    (start : baseTime+first = k) (stop : baseTime+last = l) (init : Frames r baseTime first) :
    Frames r baseTime last ∧
    ∀ j, first ≤ j → j ≤ last → ∀ d : Harness.Pipe,
      record r baseTime j d = record r baseTime first d ∧
      ∀ n, (Pipes.current r baseTime j d).index n = (Pipes.current r baseTime first d).index n := by
  obtain ⟨frames,idle,_⟩ := cf.journals _ _ _ start stop init
  refine ⟨frames,?_⟩
  intro j lo hi d
  have same : record r baseTime j d = record r baseTime first d := by
    induction lo with
    | refl => rfl
    | @step v le ih => exact (idle v le hi d).record_eq.trans (ih (by omega))
  refine ⟨same,?_⟩
  intro n
  unfold Pipes.current Journal.view Harness.Ring.index
  rw [same]

end JobChannel.HTTPS.Agent.Low.NicSys
