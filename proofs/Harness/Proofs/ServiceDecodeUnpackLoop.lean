import Harness.Proofs.ServiceDecodeUnpackSpill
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
variable {bits : BitVec 32} {ks : List Nat} {obj : Nat} {f : Index}
  {v : Member} {vs : List Member}

inductive Members (m : σ) (stop : Nat) : Nat → List Member → Prop
  | nil : Members m stop stop []
  | cons {i j : Nat} {v : Member} {vs : List Member} : Matches m i j v → Members m stop j vs → Members m stop i (v :: vs)

omit [Bindings] translation events [MemoryModel σ] [DataModel σ] in
theorem Members.range (h : Members m stop i vs) :
    i ≤ stop ∧ (i = stop ↔ vs = []) := by
  induction h with
  | nil => exact ⟨Nat.le_refl _,iff_of_true rfl rfl⟩
  | cons hd _ ih =>
    have := hd.header.step
    exact ⟨by omega,iff_of_false (by omega) (by simp)⟩

def memberPC (i stop : Nat) : Nat := if decide (i < stop) then 0x4473 else 0x45cf

def Result (s t : X86.State σ) : Option Index → Prop
  | none => Returned s t 0
  | some f => Returned s t f.bits ∧ Grid t.external (gpr s 6) f

variable [Separate σ] [StackModel σ]

omit [StackModel σ] in
theorem nextMember (p : Advanced s t obj i f) (h : Header s.external i j n)
    (root : Header s.external obj stop 1) :
    ∃ u, Outer s u (memberPC j stop) obj j f := by
  have := h.step
  have := h.bound
  have := root.step
  have := root.bound
  obtain ⟨a,ha,ga⟩ := x45b9 p.site.start (p.localRead 64 (by decide))
  rw [p.frame 64,p.row] at ga
  have pa := p.toAt.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  have addr : gpr a 6 + (gpr a 0 <<< (2 : Nat)) + 4 = cell i 4 := by
    have base : gpr a 6 = values := by rw [ga]; exact p.tableBase
    rw [base,ga]; rfl
  obtain ⟨b,hb,gb⟩ := x45bd pa.site.start
    (pa.loaded.read (addr.symm ▸ cell_area (by omega) (by decide)))
  rw [addr,pa.table (by omega) (by decide),show memLoad _ _ 32 = _ from h.next] at gb
  have pb := pa.later hb (by rw [gb]; rfl) (by rw [gb]; rfl)
  obtain ⟨c,hc,gc⟩ := x45c2 pb.site.start (pb.localRead 80 (by decide))
  rw [pb.frame 80,hb.mem,ha.mem,p.locals.last] at gc
  have pc := pb.later hc (by rw [gc]; rfl) (by rw [gc]; rfl)
  have loc : gpr c 0 + 0 = cell obj 4 := by
    rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero,gc]; rfl
  obtain ⟨d,hd,gd,fd⟩ := x45c6 pc.site.start
    (pc.loaded.read (loc.symm ▸ cell_area (by omega) (by decide)))
  have pos : dword c 15 = BitVec.ofNat 32 j := by rw [dword,gc,gb]; exact low32 _
  rw [loc,pc.table (by omega) (by decide),show memLoad _ _ 32 = _ from root.next,pos,
    u32_nat (by omega),u32_nat (by omega)] at fd
  obtain ⟨e,he,ge⟩ := x45c9 hd
  rw [fd] at he
  have pe := pc.later he (by rw [ge,gd]) (by rw [ge,gd])
  refine ⟨e,⟨⟨pe,?_,?_,?_⟩,?_,?_⟩⟩
  · rw [ge,gd,gc,gb,ga]; exact p.strings
  · rw [ge,gd,gc,gb,ga]; exact p.tableBase
  · rw [dword,ge,gd,gc,gb,ga]; exact p.current
  · rw [he.mem,hc.mem,hb.mem,ha.mem]; exact p.locals
  · rw [dword,ge,gd]; exact pos

theorem invalid (p : At s t 0x45d1) : ∃ u, Result s u none := by
  obtain ⟨a,ha,ga⟩ := x45d1 p.site.start
  rw [BitVec.xor_self] at ga
  have pa := p.later ha (by rw [ga]; rfl) (by rw [ga]; rfl)
  obtain ⟨u,pu,_⟩ := finish (val := 0) pa (by rw [dword,ga]; rfl)
  exact ⟨u,pu⟩

theorem complete (p : Outer s t 0x45cf obj i f) : ∃ u, Result s u (some f) := by
  obtain ⟨a,ha,ga⟩ := x45cf p.site.start
  have pa := p.toAt.later ha (by rw [ga]) (by rw [ga])
  obtain ⟨u,pu,mem⟩ := finish (val := f.bits) pa (by rw [dword,ga]; exact p.current)
  refine ⟨u,pu,?_⟩
  rw [mem,ha.mem]; exact p.locals.slots

theorem outerLoop (p : Outer s t 0x4473 obj i f)
    (root : Header s.external obj stop 1) (arg : dword s 7 = BitVec.ofNat 32 obj)
    (h : Members s.external stop i vs) (lt : i < stop) :
    ∃ u, Result s u (reduce obj f vs) := by
  have := root.step
  have := root.bound
  induction h generalizing f t with
  | nil => omega
  | @cons i j v vs hd tail ih =>
    obtain ⟨a,pa,cur⟩ := spillMember p hd.row.small
    obtain ⟨b,pb⟩ := scanMember pa hd cur (by omega) arg
    rw [reduce]
    cases eq : advance obj f v with
    | none =>
      rw [eq] at pb
      exact invalid pb
    | some g =>
      rw [eq] at pb
      obtain ⟨c,pc⟩ := nextMember (f := g) (obj := obj) pb hd.header root
      unfold memberPC at pc
      by_cases more : j < stop
      · rw [decide_eq_true more] at pc
        exact ih pc more
      rw [decide_eq_false more] at pc
      have emptyTail := tail.range.2.mp (Nat.le_antisymm tail.range.1 (by omega))
      rw [emptyTail]
      exact complete pc

end Fields
end JobChannel.HTTPS.Agent.ServiceElf.Decode
