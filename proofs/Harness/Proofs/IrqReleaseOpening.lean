import Harness.Proofs.IrqFiniteSimulation
import Harness.Proofs.BootBridge
import Harness.Proofs.RoleAuthority

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.Low.Irq
open X86.Machine Kernel.Spec Kernel.Spec.Platform Harness.Spec.Runtime
open JobChannel.HTTPS.Agent.Low.Channel
open JobChannel.HTTPS.Agent.Pipes (small_add word_congr)

variable {v : View} {k : Nat}

theorem FiniteSimulation.openAtCut {n : Nat} (sim : FiniteSimulation v n) (le : k ≤ n)
    (start : Open (v.real.state (v.cut k)).cpu.external) :
    Open (v.state k).cpu.external := by
  have word (p : Word) (low : p.toNat + 4 ≤ 0x220000) :
      ramReadU32 (v.state k).cpu.external p = ramReadU32 (v.real.state (v.cut k)).cpu.external p := by
    apply word_congr
    intro i hi
    have val := small_add (a := p) (i := i) (by omega)
    exact congrArg (fun b : Option UInt8 => b.getD 0)
      (sim.ram k le _ (.inl (by omega)) (outside_ist2 (by omega))).symm
  have field (i : Fin 16) (off : Nat) (le : off ≤ 908) :
      ramReadU32 (v.state k).cpu.external (Roles.procAddr i + BitVec.ofNat 64 off) =
      ramReadU32 (v.real.state (v.cut k)).cpu.external (Roles.procAddr i + BitVec.ofNat 64 off) :=
    word _ (by rw [procOffset i off (by omega)]; omega)
  constructor
  · intro i fd
    have same : number (v.state k).cpu.external i fd =
        number (v.real.state (v.cut k)).cpu.external i fd :=
      field i (776 + 4 * fd.val) (by omega)
    unfold handle
    rw [same]
    exact start.marks i fd
  · intro i
    let p := BitVec.ofNat 64 (0x211d60 + i.val * 24)
    have bound : p.toNat + 16 ≤ 0x220000 := by
      unfold p
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    unfold file
    dsimp only
    rw [word p (by omega),word (p+4) (by have : (p+4).toNat = (p).toNat + 4 := small_add (a := p) (i := 4) (by omega); omega),
      word (p+8) (by have : (p+8).toNat = (p).toNat + 8 := small_add (a := p) (i := 8) (by omega); omega),
      word (p+12) (by have : (p+12).toNat = (p).toNat + 12 := small_add (a := p) (i := 12) (by omega); omega)]
    exact start.tables i
  · intro i
    have bound : (ring i).toNat + 20 ≤ 0x220000 := by
      unfold ring
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      omega
    rw [word (ring i) (by omega),word (ring i+4) (by have : (ring i+4).toNat = (ring i).toNat + 4 := small_add (a := ring i) (i := 4) (by omega); omega),
      word (ring i+8) (by have : (ring i+8).toNat = (ring i).toNat + 8 := small_add (a := ring i) (i := 8) (by omega); omega),
      word (ring i+12) (by have : (ring i+12).toNat = (ring i).toNat + 12 := small_add (a := ring i) (i := 12) (by omega); omega),
      word (ring i+16) (by have : (ring i+16).toNat = (ring i).toNat + 16 := small_add (a := ring i) (i := 16) (by omega); omega)]
    exact start.empty i
  · exact fun i => (field i 688 (by decide)).trans (start.live i)
  · exact fun i => (field i 704 (by decide)).trans (start.net i)
  · intro i first
    obtain ⟨fs,fr⟩ := start.workspace i first
    exact ⟨(field i 708 (by decide)).trans fs,(field i 712 (by decide)).trans fr⟩

end JobChannel.HTTPS.Agent.Low.Irq
