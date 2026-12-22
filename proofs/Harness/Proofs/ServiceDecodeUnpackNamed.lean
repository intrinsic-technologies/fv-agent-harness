import Harness.Proofs.ServiceDecodeUnpackMask
set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000
namespace JobChannel.HTTPS.Agent.ServiceElf.Decode
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u v : X86.State σ} {m m' : σ} {i j k a stop pc : Nat} {x : Word}
  {raw buf bs xs ys : Bytes} {chunks : List Bytes}

variable {P Q : Nat → Prop} {c : Region} {ancestor : X86.State σ} {n l : Nat}
variable {seen : List Bytes} {opt : Option Bytes} {v : Nat}

namespace Fields
variable {bits : BitVec 32}

def extraAllowed (bs : Bytes) (kind : Nat) : Bool :=
  let k := search metadata bs 25 0
  if k = 25 then false else accepts k kind

theorem nestedRead (p : Args s) (d : Changed m m' (nested s)) (le : k ≤ 80) :
    memLoad m' (frameAt s k) 64 = memLoad m (frameAt s k) 64 := by
  have := p.depth
  have := p.top
  have := p.above
  have := p.localNat k le
  exact d.load _ _ (by omega) (by unfold nested; intros; omega)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem truncLoad (m : σ) (x : Word) : memLoad m x 32 = (memLoad m x 64).setWidth 32 := by
  apply memLoad_eq_of_memByte (by decide)
  intro i hi
  rw [← storedByte_memLoad m x (n := 64) i (by omega),storedByte_extractLsb' _ i,storedByte_extractLsb' ((memLoad m x 64).setWidth 32) i]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth]
  simp [show 8*i+j < 32 by omega]

variable [Separate σ] [StackModel σ]

theorem namedExtra (p : At s t 0x44e6) (small : i ≤ 65536) (kind : n < 32)
    (tag : field32 s.external (cell i 0) n)
    (saved : (memLoad t.external (frameAt s 48) 64).setWidth 32 = bits)
    (row : gpr t 3 = cell i 0) (strings : gpr t 14 = decoded)
    (name : CText s.external (gpr t 13) bs) :
    ∃ u, Pass s u bits (extraAllowed bs n) ∧ Changed t.external u.external (nested s) := by
  obtain ⟨a,ha,ga⟩ := x44e6 p.site.start
  rw [BitVec.xor_self] at ga
  obtain ⟨b,hb,gb⟩ := x44e9 ha
  have pb := p.later hb (by rw [gb,ga]; rfl) (by rw [gb,ga]; rfl)
  have scan : ExtraScan s b 0x44f0 i 0 bs :=
    ⟨pb,by rw [gb,ga]; exact row,by rw [gb,ga]; exact strings,by rw [gb]; rfl,
      by rw [gb,ga]; rfl,by rw [gb,ga]; exact name⟩
  obtain ⟨c,pc,dc⟩ := extraLoop (fuel := 25) scan (by decide) rfl
  rw [hb.mem] at dc
  let q := search metadata bs 25 0
  have eq : ExtraScan s c (extraPC q) i q bs := pc
  have hq : q ≤ 25 := (searchBound metadata bs 25 0).2
  change ∃ u, Pass s u bits (if q = 25 then false else accepts q n) ∧ _
  unfold extraPC at eq
  by_cases endOfTable : q = 25
  · rw [ite_eq_left endOfTable] at eq ⊢
    obtain ⟨d,hd,gd⟩ := x4511 eq.site.start
    exact ⟨d,eq.toAt.later hd (by rw [gd]) (by rw [gd]),hd.mem.symm ▸ dc⟩
  rw [ite_eq_right endOfTable] at eq ⊢
  obtain ⟨u,pu,mu⟩ := testMask (bits := bits) eq (by omega) small kind tag
    (by rw [nestedRead p.args dc (by decide),saved])
  exact ⟨u,pu,mu.symm ▸ dc⟩

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
