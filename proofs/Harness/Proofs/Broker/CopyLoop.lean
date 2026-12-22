import Harness.Proofs.Broker.CopyState
import Harness.Proofs.Broker.CopyAdvance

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
variable {l : Part} {q : Nat}
variable [Separate σ]

theorem copyStep (f : l.code.found img) (p : Copying img l origin n vs i s) (ok : i < l.count)
    (r : ByteSource s (l.source origin) raw) (len : raw.length = l.count)
    (w : WritableRange s (l.target origin) l.count)
    (above : (stackPtr origin).toNat + 8*vs.length ≤ (l.target origin).toNat) :
    ∃ t, ByteStep l.code s t (bump (l.target origin) i) (raw.get ⟨i,by omega⟩) ∧
      Copying img l origin n vs (i+1) t := by
  have pos := p.pos
  rw [Part.pc,ite_eq_left ok] at pos
  have lt : i < raw.length := by omega
  obtain ⟨a,h,e,bits⟩ := loadPart (l := l) (pos.site f).start (by rw [p.addr]; exact r.read _ lt)
  rw [p.addr,resident8 r.data _ lt] at bits
  have wa := w.move (Change.still (lo := 0) (hi := 0) h.mem)
  have addr := p.target e
  obtain ⟨b,st⟩ := storePart (l := l) h.toSite (by rw [addr]; exact wa.bytes i ok)
  rw [addr] at st
  have sp : stackPtr a = stackPtr s := e 4 (by cases l <;> decide)
  have same : stackPtr a = stackPtr origin := sp.trans (p.keep 4 (copyFree l).1)
  have pb := afterByte (pos.readOnly h sp) st wa ok (.inr (by rw [same]; exact above))
  obtain ⟨t,ht,et⟩ := advancePart (l := l) (pb.site f).start
  have index : gpr b 0 = l.cursor i := by rw [st.regs]; exact (e 0 (by cases l <;> decide)).trans p.counter
  rw [index,l.branch ok] at ht
  have next : gpr t 0 = l.cursor (i+1) := by rw [et,index]; exact l.increment _
  exact ⟨t,st.between h ht (by rw [bits]; rfl) (by cases l <;> decide),
    pb.readOnly ht (by change gpr t 4 = _; rw [et]; rfl),p.keepNext e st.regs et,next⟩

theorem copyLoop (l : Part) (f : l.code.found img) (p : Position img s l.first n vs)
    (initial : gpr s 0 = l.initial) (r : ByteSource s (l.source s) raw)
    (len : raw.length = l.count) (w : WritableRange s (l.target s) l.count)
    (below : (l.source s).toNat + raw.length ≤ (l.target s).toNat)
    (above : (stackPtr s).toNat + 8*vs.length ≤ (l.target s).toNat) :
    ∃ t, LocalPath l.code s t ∧ Position img t l.doneAt n vs ∧ Keep s t [0,l.tmp] ∧
      Change s t (l.target s).toNat ((l.target s).toNat+l.count) ∧
      Resident t.external (l.target s) raw := by
  have init : Copying img l s n vs 0 s :=
    ⟨by rw [Part.pc,ite_eq_left l.bound.1]; exact p,fun _ _ => rfl,
      by rw [Part.cursor,bump_zero,initial]⟩
  obtain ⟨t,path,last,ch,mem⟩ := fillBytes l.code raw (Copying img l s n vs)
    (x := l.target s) (by rw [len]; exact w) init (by
      intro i lt a state delta
      exact copyStep f state (by omega) (r.move delta below (Nat.le_of_lt (l.target s).isLt))
        len (w.move delta) above)
  have done := last.pos
  rw [len,Part.pc,ite_eq_right (Nat.lt_irrefl _)] at done
  rw [len] at ch
  exact ⟨t,path,done,last.keep,ch,mem⟩

end Binary

end JobChannel.Broker.Linked
