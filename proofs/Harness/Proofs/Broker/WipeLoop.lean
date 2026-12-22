import Harness.Proofs.Broker.Wiping
import Harness.Proofs.Broker.WipeStore

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace JobChannel.Broker.Linked
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u : X86.State σ}
namespace Binary

variable [DataModel σ] {img : ByteArray} {code : Region} {i j n lo hi : Nat}
  {origin a b : X86.State σ} {x y : Word} {d data raw : Bytes} {vs : List Word}
variable {k : Nat} {ra : Word}

omit [Bindings] in
theorem loopSelect (n i : Nat) (x : Word) (len : x.toNat = n) (bound : i < n) :
    (if !(x == BitVec.ofNat 64 (i+1)) then 0x600 else 0x60c : Nat) = wipePC n (i+1) := by
  have upper := x.isLt
  have eq : (x == BitVec.ofNat 64 (i+1)) = decide (i+1 = n) := by
    rw [Bool.eq_iff_iff,beq_iff_eq,← BitVec.toNat_inj,decide_eq_true_eq,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),len,eq_comm]
  rw [eq]; simp [wipePC]

variable [Separate σ]

theorem wipeStep (code : wipeCode.found img) (p : Wiping img origin x n vs i s)
    (space : WritableRange s x n) (lt : i < n)
    (away : x.toNat+n ≤ floor ∨ (stackPtr origin).toNat+8*vs.length ≤ x.toNat) :
    ∃ t, ByteStep wipeCode s t (bump x i) 0 ∧ Wiping img origin x n vs (i+1) t := by
  have pos := p.pos
  rw [wipePC,ite_eq_right (Nat.ne_of_lt lt)] at pos
  have addr : gpr s 7 + (gpr s 0 <<< 0) + 0 = bump x i := by
    rw [p.address,p.atIndex lt,BitVec.shiftLeft_zero]; exact BitVec.add_zero _
  obtain ⟨a,st⟩ := at600 (pos.site code) (by rw [addr]; exact space.bytes i lt)
  rw [addr] at st
  have sp : stackPtr s = stackPtr origin := p.saved 4 (by decide)
  have pa := afterByte pos st space lt (by rw [sp]; exact away)
  obtain ⟨b,hb,eb⟩ := at604 (pa.site code).start
  obtain ⟨d,hd,ed,f⟩ := at607 hb
  obtain ⟨t,ht,et⟩ := at60a hd
  have next : gpr b 0 = BitVec.ofNat 64 (i+1) := by
    rw [eb,st.regs,p.atIndex lt]
    exact (BitVec.ofNat_add _ _).symm
  have len : (gpr b 6).toNat = n := by rw [eb,st.regs]; exact p.length
  rw [f,next,loopSelect n i _ len lt] at ht
  have keep : Keep s t [0] := by
    intro r off
    have ne : r ≠ 0 := by simpa using off
    rw [et,ed,eb,st.regs]
    simp only [setReg,ne,↓reduceIte]
  have saved : Keep origin t [0,5] :=
    fun r ok => (keep r (fun bad => ok (by simp at bad; simp [bad]))).trans (p.saved r ok)
  exact ⟨t,st.between (pos.site code).start ht rfl,
    pa.readOnly ht (by change gpr t 4 = _; rw [keep 4 (by decide)]; exact (congrFun st.regs 4).symm),
    saved,fun _ => by rw [et,ed,next],(keep 7 (by decide)).trans p.address,
    by rw [keep 6 (by decide)]; exact p.length⟩

theorem wipeLoop (code : wipeCode.found img) (p : Wiping img origin x n vs 0 s)
    (space : WritableRange s x n)
    (away : x.toNat+n ≤ floor ∨ (stackPtr origin).toNat+8*vs.length ≤ x.toNat) :
    ∃ t, LocalPath wipeCode s t ∧ Wiping img origin x n vs n t ∧
      Change s t x.toNat (x.toNat+n) ∧ Resident t.external x (List.replicate n 0) := by
  have full := fillBytes wipeCode (List.replicate n 0) (Wiping img origin x n vs)
    (x := x) (by rw [List.length_replicate]; exact space) p
  simp only [List.length_replicate,List.getElem_replicate] at full
  exact full (fun i lt a state ch => wipeStep code state (space.move ch) lt away)

end Binary

end JobChannel.Broker.Linked
