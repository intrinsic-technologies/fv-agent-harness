import Harness.Proofs.ServiceDecodeHistoryIndex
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

theorem AtHistory.emit (p : AtHistory s t i bs) (site : Binary.Site historyCode u j)
    (path : Walk t u) (sp : stackPtr u = stackPtr t) (dst : gpr u 3 = bump (gpr t 3) xs.length)
    (ch : Changed t.external u.external (fun k => LocalWrites s 0 k ∨ SpanAt (gpr t 3) xs.length k))
    (out : Resident u.external (gpr t 3) xs) (fit : bs.length + xs.length ≤ (dword s 1).toNat) :
    AtHistory s u j (bs ++ xs) := by
  have := p.dest
  have := p.args.high
  obtain ⟨lo,hi⟩ := p.args.room
  refine ⟨site,p.args,p.path.join path,?_,sp.trans p.sp,?_,?_,by rw [List.length_append]; exact fit⟩
  · rw [List.length_append]
    exact (p.delta.widen (by unfold LocalWrites SpanAt; intros; omega)).trans
      (ch.widen (by unfold LocalWrites SpanAt; intros; omega))
  · rw [List.length_append,bump_add,← p.output]; exact dst
  · exact (ch.bytes p.bytes (by omega) (by unfold LocalWrites SpanAt; intros; omega)).append
      (p.output ▸ out)

variable [Separate σ]

theorem historyComma (r : Row s t 0x4042 bs a i) (fit : bs.length+1 ≤ (dword s 1).toNat) :
    ∃ u, Row s u 0x4048 (bs ++ [44]) a i := by
  have := r.dest
  have := r.args.high
  have := r.args.low
  have area : Area (gpr t 3) 1 := .inr (.inr (.inr (.inr (by omega))))
  obtain ⟨b,w⟩ := x4042 r.toSite (by rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero]; exact r.loaded.write area)
  rw [show (0 : Word) = 0#64 from rfl,BitVec.add_zero] at w
  have ch : Changed t.external b.external (SpanAt (gpr t 3) 1) := by
    rw [w.mem]
    exact change _ _ _ (by omega)
  have site : Binary.Site historyCode b 0x4045 :=
    ⟨w.ready,w.rip,r.wide,(ch.live r.loaded).code historyFound⟩
  obtain ⟨c,hc,gc⟩ := x4045 site.start
  have out : Resident b.external (gpr t 3) [44] := by
    rw [w.mem]
    exact r.loaded.put (a := t) _ 44 area
  refine ⟨c,r.toAtHistory.emit hc.toSite ((walk_one w.next).join hc.path) ?_ ?_ ?_ ?_ fit,?_,?_,?_⟩
  · change gpr c 4 = _
    rw [gc,w.regs]; rfl
  · rw [gc,w.regs]; rfl
  · rw [hc.mem]; exact ch.widen (fun _ h => .inr h)
  · rw [hc.mem]; exact out
  · rw [dword,gc,w.regs]; exact r.initial
  · rw [gc,w.regs]; exact r.base
  · rw [dword,gc,w.regs]; exact r.index

theorem historySeparator {first : Bool} (r : Row s t 0x403d bs a i) (small : i ≤ 65536)
    (ord : if first then i = a+1 else a+1 < i)
    (fit : bs.length + (if first then 0 else 1) ≤ (dword s 1).toNat) :
    ∃ u, Row s u 0x4048 (bs ++ (if first then [] else [44])) a i := by
  obtain ⟨b,hb,gb,fb⟩ := x403d r.toSite.start
  obtain ⟨c,hc,gc⟩ := x4040 hb
  rw [fb,r.index,r.initial] at hc
  have now : Row s c _ bs a i :=
    ⟨r.toAtHistory.later hc (by rw [gc,gb]) (by rw [gc,gb]),
      by rw [dword,gc,gb]; exact r.initial,by rw [gc,gb]; exact r.base,
      by rw [dword,gc,gb]; exact r.index⟩
  cases first with
  | true =>
    change i = a+1 at ord
    rw [ord,beq_self_eq_true] at now
    simp only [ord,ite_true,List.append_nil]
    exact ⟨c,now⟩
  | false =>
    change a+1 < i at ord
    have ne : BitVec.ofNat 32 i ≠ BitVec.ofNat 32 (a+1) := by
      rw [Ne,← BitVec.toNat_inj,u32_nat (by omega),u32_nat (by omega)]
      omega
    rw [beq_eq_false_iff_ne.mpr ne] at now
    exact historyComma now fit

end JobChannel.HTTPS.Agent.ServiceElf.Decode
