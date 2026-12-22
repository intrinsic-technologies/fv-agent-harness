import Harness.Proofs.ServiceDecodeRememberScan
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
structure CheckingId (s t : X86.State σ) (pc i : Nat) : Prop extends Callee s t pc Nowhere where
  value : dword t 3 = BitVec.ofNat 32 i
  zero : dword t 14 = 0
  base : gpr t 12 = values
  idx : gpr t 15 = rowIndex i

theorem CheckingId.later (p : CheckingId s t pc i) (q : Cursor rememberCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) (a : gpr u 3 = gpr t 3)
    (b : gpr u 14 = gpr t 14) (d : gpr u 12 = gpr t 12) (e : gpr u 15 = gpr t 15) :
    CheckingId s u j i :=
  ⟨p.toCallee.later q bp sp,(congrArg (BitVec.setWidth 32) a).trans p.value,
    (congrArg (BitVec.setWidth 32) b).trans p.zero,d.trans p.base,e.trans p.idx⟩

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem CText.first (h : CText m x bs) : memLoad m x 8 = 0 ↔ bs = [] := by
  have val := resident8 h.bytes 0 (by simp)
  rw [bump_zero] at val
  rw [val]
  have clean := h.clean
  cases bs with
  | nil => exact iff_of_true rfl rfl
  | cons b bs =>
    have ne : b ≠ 0 := fun eq => clean (List.mem_cons.mpr (.inl eq.symm))
    exact iff_of_false (by intro z; exact ne (UInt8.toBitVec_inj.mp z)) (by simp)

variable [Separate σ] [StackModel σ]

theorem rememberScan (p : CheckingId s t 0x4649 i)
    (h : Seen s.external seen) (str : StringRow s.external i bs) :
    (if seen.length < 137 ∧ bs ∉ seen then ∃ u, RememberDone s u seen (seen ++ [bs]) 1
     else ∃ u, RememberDone s u seen seen 0) := by
  have := h.bound
  obtain ⟨a,ha,ga⟩ := x4649 (p.site rememberFound).start
    (p.loaded.read (.inr (.inr (.inl (by decide)))))
  have count : memLoad t.external 0x1008a7744 32 = _ := (p.names h).count
  rw [count,u32_widen (by omega)] at ga
  have val : dword a 0 = BitVec.ofNat 32 seen.length := by rw [dword,ga]; exact u32_narrow
  obtain ⟨b,hb,gb,fb⟩ := x464f ha
  obtain ⟨c,hc,gc⟩ := x4654 hb
  rw [fb,val] at hc
  have pc := p.toCallee.later hc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  by_cases full : seen.length = 137
  · rw [ite_eq_right (fun w => by omega)]
    rw [full] at pc
    apply rememberSame pc h _ (by decide)
    rw [dword,gc,gb,ga]; exact p.zero
  have room : seen.length < 137 := by omega
  have ne : BitVec.ofNat 32 seen.length ≠ 137 := by
    rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact full
  rw [beq_eq_false_iff_ne.mpr ne] at pc
  obtain ⟨d,hd,gd,fd⟩ := x4656 (pc.site rememberFound).start
  obtain ⟨e,he,ge⟩ := x4658 hd
  have n : dword c 0 = BitVec.ofNat 32 seen.length := by rw [dword,gc,gb]; exact val
  rw [fd,n] at he
  by_cases z : seen.length = 0
  · have empty := List.length_eq_zero_iff.mp z
    rw [ite_eq_left ⟨room,by simp [empty]⟩]
    rw [z] at he
    obtain ⟨u,hu,gu⟩ := x46af he
    rw [BitVec.xor_self] at gu
    have pu := pc.later hu (by rw [gu,ge,gd]; rfl) (by rw [gu,ge,gd]; rfl)
    exact rememberInsert pu h room str (by rw [dword,gu,ge,gd,gc,gb,ga]; exact p.value)
      (by rw [gu,z]; rfl)
  have pos : 0 < seen.length := by omega
  have nz : BitVec.ofNat 32 seen.length ≠ 0 := by
    rw [Ne,← BitVec.toNat_inj,u32_nat (by omega)]; exact z
  rw [beq_eq_false_iff_ne.mpr nz] at he
  obtain ⟨f,hf,gf⟩ := x465a he
  obtain ⟨g,hg,gg⟩ := x465e hf
  obtain ⟨k,hk,gk⟩ := x4662 hg
  obtain ⟨r,hr,gr⟩ := x4669 hk
  obtain ⟨u,hu,gu⟩ := x466c hr
  rw [BitVec.xor_self] at gr gu
  have pu := pc.later hu (by rw [gu,gr,gk,gg,gf,ge,gd]; rfl) (by rw [gu,gr,gk,gg,gf,ge,gd]; rfl)
  have scan : RememberScanning s u 0x466f i 0 := by
    refine ⟨pu,?_,?_,?_,?_,?_⟩
    · rw [dword,gu,gr,gk,gg,gf,ge,gd,gc,gb,ga]; exact p.value
    · rw [dword,gu,gr]; rfl
    · have base : gpr e 12 = values := by rw [ge,gd,gc,gb,ga]; exact p.base
      have idx : gpr e 15 = rowIndex i := by rw [ge,gd,gc,gb,ga]; exact p.idx
      rw [gu,gr,gk,gg,gf,base,idx]
      change values + _ + (0 : Word) + 12 = _
      rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero]; rfl
    · rw [gu]; rfl
    · rw [gu,gr,gk]; rfl
  have loop := scanLoop scan h room pos str
  rw [List.drop_zero] at loop
  split at loop
  · next hit => rw [ite_eq_right (fun w => w.2 hit)]; exact loop
  · next fresh => rw [ite_eq_left ⟨room,fresh⟩]; exact loop

end JobChannel.HTTPS.Agent.ServiceElf.Decode
