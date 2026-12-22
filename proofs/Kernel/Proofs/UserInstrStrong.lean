import Kernel.Proofs.UserInstrPrefix

namespace Kernel.Proofs.Direct.UserInstr
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

structure StrongerCode (t : BusCpu) : Prop where
  code : t.CS.is_code = some true
  data : t.CS.is_64bit_mode_data_segment = some false

def Returns : Result Unit → Prop
  | .ok () => True
  | .error (.raised (.Exception_Info _)) => True
  | _ => False

def StrongExit (i : Fin 16) (s : BusCpu) (r : Result Unit) (t : BusCpu) : Prop :=
  FetchExit i s r t ∧ (Returns r → t.CPL = 3 → StrongerCode t)

def StrongReplay [Bindings] (i : Fin 16) (s : BusCpu) : Prop :=
  ∃ r t, Fetch_And_Execute.run s = some (r,t) ∧ StrongExit i s r t ∧
  ∀ st m es, AgreeOn (ReadSet i) m s.external.ram → StackSupport s.external.ram m →
    ∃ u, Fetch_And_Execute.run (perturb s st m es) = some (r,u) ∧
      ReplayWith es t u s.external.ram m ∧ StrongExit i (perturb s st m es) r u

variable {i : Fin 16} {s z : BusCpu}

structure Ready (s : BusCpu) : Prop where
  user : s.CPL = 3
  flat : FlatCode64 s.CS
  code : StrongerCode s
  csStack : s.CS.is_stack = some false
  active : s.Thread_Status = .THREAD_ACTIVE
  stack : s.SS.is_stack = some true
  descriptor : s.SS.descriptor_valid = some true
  concurrent : s.Concurrent_Exception.valid = false
  uart : s.external.writesRev = []
  stores : s.external.storesRev = []

theorem Ready.variant (h : Ready s) (v : Prefix.Variant i s z) : Ready z := by
  obtain ⟨_,_,_,_,rfl⟩ := v
  exact ⟨h.user,h.flat,⟨h.code.code,h.code.data⟩,h.csStack,h.active,h.stack,h.descriptor,
    h.concurrent,h.uart,h.stores⟩

theorem Ready.post (h : Ready s) (n : Nat) : Post i (ramCpu s) (afterFetches s n) := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,.inl h.user,
    fun _ _ => rfl,?_,?_,h.uart,?_⟩
  · change extractNewPortReads s.traceEventsRev.length s.traceEventsRev = []
    simp [extractNewPortReads,extractNewPortEvents]
  · change extractNewPortWrites s.traceEventsRev.length s.traceEventsRev = []
    simp [extractNewPortWrites,extractNewPortEvents]
  · change ∀ x ∈ s.external.storesRev, _
    rw [h.stores]
    intro x hx
    contradiction

theorem Ready.codeOK (h : Ready s) (n : Nat) : CodeOK s (afterFetches s n) := by
  refine ⟨rfl,h.flat,h.csStack,?_,?_⟩
  · change s.CS.is_code.isSome
    rw [h.code.code]
    rfl
  · change s.CS.is_64bit_mode_data_segment.isSome
    rw [h.code.data]
    rfl

theorem Ready.fault (h : Ready s) (n : Nat) (info : Exception_Info)
    (vector : info.vector = GP_Exception ∨ info.vector = PF_Exception ∨ info.vector = UD_Exception) :
    StrongExit i s (.error (.raised (.Exception_Info info))) (afterFetches s n) := by
  refine ⟨.fault info ?_ ?_ h.active h.stack h.descriptor (h.post n) h.user (h.codeOK n)
    h.concurrent ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => id,id⟩,fun _ _ => ⟨h.code.code,h.code.data⟩⟩
  · rcases vector with v | v | v <;> rw [v] <;> decide
  · rcases vector with v | v | v <;> rw [v] <;> intro hv <;> contradiction

theorem StrongReplay.fetches [Bindings] (r : Result Unit) (n : Nat)
    (run : ∀ z, Prefix.Variant i s z → Fetch_And_Execute.run z = some (r,afterFetches z n))
    (post : ∀ z, Prefix.Variant i s z → StrongExit i z r (afterFetches z n)) :
    StrongReplay i s := by
  refine ⟨r,_,run s (.self i s),post s (.self i s),?_⟩
  intro st m es eq _
  have v : Prefix.Variant i s (perturb s st m es) := ⟨st,m,es,eq,rfl⟩
  exact ⟨_,run _ v,⟨rfl,rfl,rfl,rfl,fun _ h => h⟩,post _ v⟩

theorem StrongReplay.fault [Bindings] (h : Ready s) (n : Nat) (info : Exception_Info)
    (vector : info.vector = GP_Exception ∨ info.vector = PF_Exception ∨ info.vector = UD_Exception)
    (run : ∀ z, Prefix.Variant i s z → Fetch_And_Execute.run z =
      some (.error (.raised (.Exception_Info info)),afterFetches z n)) : StrongReplay i s :=
  .fetches _ n run fun _ v => (h.variant v).fault n info vector

end Kernel.Proofs.Direct.UserInstr
