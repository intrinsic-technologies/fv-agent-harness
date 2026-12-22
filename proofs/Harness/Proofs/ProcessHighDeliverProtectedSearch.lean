import Harness.Proofs.ProcessHighDeliverProtectedIdentify
import Harness.Proofs.HighAdmitProtectedLeaves

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
set_option backward.isDefEq.lazyWhnfCore true

namespace JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open ServiceElf.Transport (ProtectedWalk SafeReturn)
open ToolsArgs (slotSP libSpill)
open JobChannel.Controller (word word32 natWord32 widen32 shrink32)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
  {s t u a b : X86.State σ} {m m' m'' : σ} {x y : Word}
  {P Q : Nat → Prop} {n i j k : Nat} {bs xs ys : Bytes} {c : Region}
variable {r : Routine} {state : History.State} {v : History.State × Bytes} {pc : Nat}
open _root_.JobChannel.Harness
variable {proj body tail : Bytes}

variable {raw : Bytes} {fn : Decoder} {pair : Bytes × Bytes} {items : List Item} {fresh : List Bytes}

variable {acc todo : List Item} {it : Item} {call : Call} {ch : UInt8}

section
variable [StackModel σ] [Separate σ]

theorem certEqualSizes (h : ProtectedSearch s t 0x2d20 state raw pair items acc call todo fresh i)
    (id : Identity t.external i xs) (size : call.id.length = xs.length) :
    (call.id = xs ∧ ProtectedReturns .receive s (close state)) ∨
      (call.id ≠ xs ∧ ∃ u, ProtectedSearch s u 0x2d43 state raw pair items acc call todo fresh i) := by
  obtain ⟨a,pa,ga⟩ := step2d20 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2d23 pa
  obtain ⟨c,pc,gc⟩ := step2d26 pb
  have hc := h.toProtectedGuarded.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := step2d29 pc (by rw [addr9 hc.toWork]; exact slotRead hc.toWork 9)
  have hd := h.toProtectedGuarded.move pd (by rw [gd,gc,gb,ga]; rfl) (by rw [gd,gc,gb,ga]; rfl)
  have src : Static d.external (gpr d 7) call.id := by
    rw [pd.mem,gd,gc,gb,ga]
    change Static _ (gpr t 14) _
    rw [h.ptr]; exact h.check.item.idBytes
  have dst : Static d.external (gpr d 6) xs := by
    have idx := id.index
    have pos := idAddr i idx
    have lim := id.size
    have addr' : (idPtr i + 1).toNat = (idPtr i).toNat + 1 := addr _ 1 (by omega)
    rw [pd.mem,gd,gc,gb,ga]
    change Static _ (gpr t 12) _
    rw [h.record]; exact ⟨id.buffer,by omega⟩
  have num : gpr d 2 = word call.id.length := by rw [gd,addr9 hc.toWork,pc.mem]; exact h.slot9
  obtain ⟨e,cmp,eq⟩ := hd.compare (step2d2d hd.toSite) src dst num size
  have he := hd.lib cmp (by decide)
  obtain ⟨f,pf,gf,ff⟩ := step2d32 (PrivateCursor.start he.toSite)
  obtain ⟨g,pg,gg⟩ := step2d34 pf
  rw [ff] at pg
  simp only [beq_iff_eq,eq] at pg
  have hg := he.same pg (gg.trans gf)
  by_cases same : call.id = xs
  · rw [ite_eq_left same] at hg
    exact .inl ⟨same,certReject hg⟩
  rw [ite_eq_right same] at hg
  obtain ⟨q,pq,gq⟩ := step2d3a (PrivateCursor.start hg.toSite) (hg.saved.live.read (.inl (.inl (by decide))))
  obtain ⟨u,pu,gu⟩ := step2d40 pq
  have hu := hg.move pu (by rw [gu,gq]; rfl) (by rw [gu,gq]; rfl)
  have sp := depth hd.toWork
  have low := below hd.toWork
  have enough := sp
  unfold Space at enough
  have change : Delta t.external g.external (Below d 16) := by rw [pg.mem,← pd.mem]; exact cmp.delta
  have check : Checking s g.external state raw pair items acc call todo fresh :=
    ⟨h.check.toCurrent.scratch (change.widen (by unfold Scratch Below; intros; omega)) sp,
      h.check.stride.move change sp (by unfold Free Below; intros; omega),h.check.room⟩
  have saved := h.slot9.move change sp (by unfold Free Below; intros; omega)
  refine .inr ⟨same,u,hu,pu.mem.symm ▸ check,pu.mem.symm ▸ saved,?_,?_,?_,?_,?_,?_⟩
  · rw [gu,gq,gg,gf]; change gpr e 13 = _
    rw [cmp.saved 13 (by decide),gd,gc,gb,ga]; exact h.start
  · rw [gu,gq,gg,gf]; change gpr e 14 = _
    rw [cmp.saved 14 (by decide),gd,gc,gb,ga]; exact h.ptr
  · rw [octet,gu,dword,gq,gg,gf]
    change (((gpr e 15).setWidth 32).setWidth 64).setWidth 8 = _
    rw [cmp.saved 15 (by decide),gd,gc,gb,ga,dword]
    exact (lowByte _).trans h.byte
  · rw [gu,gq,gg,gf]; change gpr e 3 = _
    rw [cmp.saved 3 (by decide),gd,gc,gb,ga]; exact h.index
  · rw [gu,gq,gg,gf]; change gpr e 12 = _
    rw [cmp.saved 12 (by decide),gd,gc,gb,ga]; exact h.record
  rw [gu,gq,check.seen.count]; exact widen32 (by have := check.room; omega)

theorem certSearchOne (h : ProtectedSearch s t 0x2d19 state raw pair items acc call todo fresh i)
    (lt : i < fresh.length) :
    (call.id = fresh[i] ∧ ProtectedReturns .receive s (close state)) ∨
      (call.id ≠ fresh[i] ∧ ∃ u, ProtectedSearch s u 0x2d43 state raw pair items acc call todo fresh i) := by
  have id := h.check.seen.records i lt
  have idx := id.index
  have pos := idAddr i idx
  have loc : gpr t 12 + 0xffffffffffffffff = idPtr i := by rw [h.record,subOne]
  obtain ⟨a,pa,ga,fa⟩ := step2d19 (PrivateCursor.start h.toSite)
    (by rw [loc]; exact h.saved.live.read (.inl (.inl (by omega))))
  obtain ⟨b,pb,gb⟩ := step2d1e pa
  have first := id.size
  have second : call.id.length ≤ 64 := h.check.item.idOk.1.2
  have test : (BitVec.ofNat 8 fresh[i].length == BitVec.ofNat 8 call.id.length) = true ↔
      call.id.length = fresh[i].length := by
    rw [beq_iff_eq]
    constructor
    · intro eq
      have val := congrArg BitVec.toNat eq
      rw [byteNat (by omega),byteNat (by omega)] at val
      exact val.symm
    intro eq; rw [eq]
  rw [fa,loc,id.len,h.byte] at pb
  have hb := h.same pb (gb.trans ga)
  by_cases same : call.id.length = fresh[i].length
  · rw [test.mpr same] at hb
    exact certEqualSizes hb (pb.mem.symm ▸ id) same
  have ne := Bool.eq_false_iff.mpr (fun bad => same (test.mp bad))
  rw [ne] at hb
  exact .inr ⟨fun eq => same (congrArg List.length eq),b,hb⟩

end

theorem certNextSearch (h : ProtectedSearch s t 0x2d43 state raw pair items acc call todo fresh i)
    (lt : i < fresh.length) :
    ∃ u, ProtectedSearch s u (if i+1 < fresh.length then 0x2d19 else 0x2d51)
      state raw pair items acc call todo fresh (i+1) ∧ gpr u 0 = word fresh.length := by
  obtain ⟨a,pa,ga⟩ := step2d43 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2d46 pa
  obtain ⟨c,pc,gc⟩ := step2d48 pb
  obtain ⟨d,pd,gd,fd⟩ := step2d4c pc
  obtain ⟨u,pu,gu⟩ := step2d4f pd
  have bound := h.check.room
  have num : gpr c 0 = word fresh.length := by
    rw [gc,gb,dword,ga]; change ((gpr t 1).setWidth 32).setWidth 64 = _
    rw [h.count,narrowWord,widen32 (by omega)]
  have idx : gpr c 3 = word (i+1) := by rw [gc,gb,ga,h.index]; exact plusOne _
  rw [fd,idx,num,Controller.natWord (by omega),Controller.natWord (by omega)] at pu
  simp only [decide_eq_true_eq] at pu
  have hu := h.toProtectedGuarded.move pu (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl)
  refine ⟨u,⟨hu,pu.mem.symm ▸ h.check,pu.mem.symm ▸ h.slot9,?_,?_,?_,
    by rw [gu,gd,idx],?_,?_⟩,by rw [gu,gd,num]⟩
  · rw [gu,gd,gc,gb,ga]; exact h.start
  · rw [gu,gd,gc,gb,ga]; exact h.ptr
  · rw [octet,gu,gd,gc,gb,ga]; exact h.byte
  · rw [gu,gd,gc,gb,ga]; change gpr t 12 + 0x41 = _
    rw [h.record,nextID]
  rw [gu,gd,gc,gb,ga]; exact h.count

variable [StackModel σ]

theorem certEndSearch (h : ProtectedSearch s t 0x2d51 state raw pair items acc call todo fresh i)
    (full : gpr t 0 = word fresh.length) :
    ∃ u, ProtectedIDAt s u 0x2d65 state raw pair items acc call todo fresh := by
  obtain ⟨a,pa,ga,fa⟩ := step2d51 (PrivateCursor.start h.toSite)
  obtain ⟨b,pb,gb⟩ := step2d54 pa
  have nz : (octet t 8 == 0) = false := by
    rw [h.byte,beq_eq_false_iff_ne]
    intro bad
    have eq := congrArg BitVec.toNat bad
    have ok : 0 < call.id.length ∧ call.id.length ≤ 64 := h.check.item.idOk.1
    rw [byteNat (by omega)] at eq; change _ = 0 at eq; omega
  rw [fa,nz] at pb
  obtain ⟨c,pc,gc⟩ := step2d56 pb
  have hc := h.toProtectedGuarded.move pc (by rw [gc,gb,ga]; rfl) (by rw [gc,gb,ga]; rfl)
  obtain ⟨d,pd,gd⟩ := step2d5d pc (by rw [addr9 hc.toWork]; exact slotRead hc.toWork 9)
  obtain ⟨u,pu,gu⟩ := step2d61 pd
  refine ⟨u,h.toProtectedGuarded.move pu (by rw [gu,gd,gc,gb,ga]; rfl) (by rw [gu,gd,gc,gb,ga]; rfl),
    pu.mem.symm ▸ h.check,?_,?_,?_,?_,?_,?_⟩
  · rw [gu,gd,gc,gb,ga]; exact h.start
  · rw [gu,gd,gc,gb,ga]; exact h.ptr
  · rw [octet,gu,gd,gc,gb,ga]; exact h.byte
  · rw [gu,gd,addr9 hc.toWork,pc.mem]; exact h.slot9
  · rw [gu,gd,gc]; rfl
  rw [gu,gd,gc,gb,ga]; exact full

variable [Separate σ]

theorem certSearch {t : X86.State σ} {i : Nat} (h : ProtectedSearch s t 0x2d19 state raw pair items acc call todo fresh i)
    (lt : i < fresh.length) (before : ∀ j, ∀ hj : j < fresh.length, j < i → call.id ≠ fresh[j]) :
    (call.id ∈ fresh ∧ ProtectedReturns .receive s (close state)) ∨
    (call.id ∉ fresh ∧ ∃ u, ProtectedIDAt s u 0x2d65 state raw pair items acc call todo fresh) := by
  rcases certSearchOne h lt with ⟨eq,stop⟩ | ⟨ne,u,hu⟩
  · exact .inl ⟨eq.symm ▸ List.getElem_mem lt,stop⟩
  have next : ∀ j, ∀ hj : j < fresh.length, j < i+1 → call.id ≠ fresh[j] := by
    intro j hj small
    by_cases e : j = i
    · subst j; exact ne
    exact before j hj (by omega)
  obtain ⟨v,hv,num⟩ := certNextSearch hu lt
  by_cases more : i+1 < fresh.length
  · rw [ite_eq_left more] at hv
    exact certSearch hv more next
  rw [ite_eq_right more] at hv
  refine .inr ⟨?_,certEndSearch hv num⟩
  intro bad
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp bad
  exact next j hj (by omega) eq.symm
termination_by fresh.length - i
decreasing_by omega

theorem certUnique (h : ProtectedTagged s t state raw pair items acc (.call call) todo fresh) :
    (remember fresh call.id = none ∧ ProtectedReturns .receive s (close state)) ∨
    (remember fresh call.id = some (fresh ++ [call.id]) ∧
      ∃ u, ProtectedIDAt s u 0x2d65 state raw pair items acc call todo fresh) := by
  obtain ⟨a,header⟩ := certReadID h
  rcases certTableRoom header with stopped | ⟨b,hb⟩
  · exact .inl stopped
  have good := h.cur.item.idOk
  have room : fresh.length < callCapacity := hb.check.room
  have add (ne : call.id ∉ fresh) : remember fresh call.id = some (fresh ++ [call.id]) :=
    ite_eq_left ⟨good.1,room,ne,good.2⟩
  rcases certBeginSearch hb with ⟨empty,finish⟩ | ⟨pos,c,hc⟩
  · exact .inr ⟨add (by simp [List.length_eq_zero_iff.mp empty]),finish⟩
  rcases certSearch hc pos (fun _ _ bad => False.elim (Nat.not_lt_zero _ bad)) with
    ⟨dup,stop⟩ | ⟨ne,finish⟩
  · exact .inl ⟨ite_eq_right (fun yes => yes.2.2.1 dup),stop⟩
  exact .inr ⟨add ne,finish⟩

end JobChannel.HTTPS.Agent.ServiceElf.History.Machine.Delivery.Protected
