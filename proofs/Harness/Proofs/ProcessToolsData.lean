import Harness.Proofs.ProcessToolsBuffers

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2500000
namespace JobChannel.HTTPS.Agent.ProcessTools
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec.Guarantees.ProcessView (FirstVisit)
open JobChannel.Startup JobChannel.CoreTransfer
open JobChannel.Controller (word)
open Harness.Spec.Runtime ToolsShared ToolsEffects
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual
variable {r : KernelRun} {k n j : Nat} {s : CPU} {m m' : Mem} {a : Nat}

private theorem byteOfWord (b : Nat → UInt8) (i : Nat) (hi : i < 8) :
    b i = storedByte (word ((List.range 8).foldr (fun t v => (b t).toNat + 256*v) 0)) i := by
  have b0 := (b 0).toNat_lt
  have b1 := (b 1).toNat_lt
  have b2 := (b 2).toNat_lt
  have b3 := (b 3).toNat_lt
  have b4 := (b 4).toNat_lt
  have b5 := (b 5).toNat_lt
  have b6 := (b 6).toNat_lt
  have b7 := (b 7).toNat_lt
  apply UInt8.toNat_inj.mp
  rw [storedByte,UInt8.toNat_ofNat',Nat.shiftRight_eq_div_pow,word,BitVec.toNat_ofNat,
    show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldr_cons,List.foldr_nil]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def DataWords (m : Mem) : Prop :=
  ∀ a, 0xc000 ≤ a → a+8 ≤ 0xc0b8 → memLoad m (pcAt a) 64 = word (fileWord a)

private theorem dataAddress (high : a+8 ≤ 0xc0b8) :
    (pcAt a).toNat = 0x100000000 + a := by
  rw [pcAt,BitVec.toNat_add,BitVec.toNat_ofNat]
  change (0x100000000+a%2^64)%2^64 = _
  rw [Nat.mod_eq_of_lt (show a < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem wordsOfBytes (here : At r j 1 s) (maps : Mappings (r.state j) 1)
    (bytes : ∀ a, 0xc000 ≤ a → a < 0xc0b8 →
      Kernel.Spec.PageTable.userMappedByte (r.state j).cpu.external (0x100000000+a)
        (ToolsElf.atOffset (0x1000+a)) 1) : DataWords s.external := by
  intro a low high
  have addr := dataAddress high
  apply memLoad_eq_of_memByte (by decide)
  intro i lt
  let x := bump (pcAt a) i
  have off : x.toNat = 0x100000000 + (a+i) := by
    rw [show x = bump (pcAt a) i from rfl,bump_nat _ _ (by omega),addr,Nat.add_assoc]
  have live : Window.IsMapped pages x.toNat := by
    rw [off]
    simp only [Window.IsMapped,Window.startVA,Window.extent,pages,decide_eq_true_eq]
    omega
  have lookup := bytes (a+i) (by omega) (by omega)
  rw [← off,← Nat.add_assoc] at lookup
  obtain ⟨w,p,map,read⟩ := lookup
  change (PhysicalMemory.read s.external x).getD 0 = _
  rw [← here.ram x live,physical (maps x live) map]
  change (PhysicalMemory.read (r.state j).cpu.external p).getD 0 = _
  rw [read]
  exact byteOfWord (fun t => ToolsElf.atOffset (0x1000+a+t)) i lt

theorem first_words (pv : ToolsView r k n)
    (pin : r.world.elfTools = ToolsElf.image) (hi : j ≤ k+n)
    (first : FirstVisit r.state 1 j) (here : At r j 1 s) : DataWords s.external :=
  wordsOfBytes here (firstMappings pv pin hi first) (first_data pv pin hi first)

theorem DataWords.kept {P : Nat → Prop} (words : DataWords m)
    (diff : Changed m m' P) (outside : ∀ j, 0x10000c000 ≤ j → j < 0x10000c0b8 → ¬ P j) :
    DataWords m' := by
  intro a low high
  have addr := dataAddress high
  rw [diff.load _ _ (by omega) (by intros; apply outside <;> omega)]
  exact words a low high

end JobChannel.HTTPS.Agent.ProcessTools
