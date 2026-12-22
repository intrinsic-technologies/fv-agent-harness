import Harness.Proofs.ProcessService.HighUnpackOps
import Harness.Proofs.HighStrcmpSpec
import Harness.Proofs.ServiceObservableLibSet

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

open scoped JobChannel.HTTPS.Agent.ServiceElf.Transport.DecoderScope

namespace JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open _root_.JobChannel.Harness
open ToolsArgs (slotSP savedMemory libSpill writePrefix)
open Transport (CertCursor CertWalk CertStep SafeReturn HighStrcmp certMemsetRet)

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [translation : Translate_Linear_To_Physical.Semantics σ]
    [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ] [DataModel σ]
    {s t u v : X86.State σ} {i j k stop pc n : Nat} {x : Word}
    {bs xs ys : Bytes} {bits : BitVec 32} {ok : Bool} {ks : List Nat}
    {obj : Nat} {f : Index} {vs : List Member}

structure Position (s t : X86.State σ) (pc : Nat) : Prop extends toFrame : Fields.At s t pc where
  safe : SafeReturn (stackTop s)
  cert : CertWalk s t

theorem Position.later (p : Position s t pc) (q : CertCursor unpackCode t u j)
    (bp : gpr u 5 = gpr t 5) (sp : gpr u 4 = gpr t 4) : Position s u j :=
  ⟨p.toFrame.later q.toCursor bp sp,p.safe,p.cert.join q.cert⟩

variable [Separate σ]

theorem Position.store (p : Position s t pc) (w : Checked.PutBlock t u j (frameAt s k) x)
    (lo : 48 ≤ k) (hi : k ≤ 80) :
    Position s u j ∧ Changed t.external u.external (SpanAt (frameAt s k) 8) ∧
      memLoad u.external (frameAt s k) 64 = x := by
  obtain ⟨a,d,r⟩ := p.toFrame.store w.toPutBlock lo hi
  exact ⟨⟨a,p.safe,p.cert.join (.one w.cert)⟩,d,r⟩

variable [StackModel σ]

theorem finish {val : BitVec 32} (p : Position s t 0x45d4) (eq : dword t 12 = val) :
    ∃ u, Returned s u val ∧ u.external = t.external ∧ CertWalk s u := by
  obtain ⟨a,ha,ga⟩ := x45d4 (CertCursor.start p.site)
  obtain ⟨b,hb,gb⟩ := x45d7 ha
  have path := p.cert.join hb.cert
  have endState : Checked.Exiting unpackCode s b 0x45db 6 t.external (val.setWidth 64) := by
    refine ⟨⟨hb.toSite,path.forget,hb.mem,?_,by intros; omega,?_⟩,path⟩
    · change gpr b 4 = _
      rw [gb,ga]
      change stackPtr t + 40 = _
      rw [p.sp,BitVec.sub_add_cancel]
    · rw [gb,ga,eq]; rfl
  have layout := restore p.args.room p.args.loaded p.args.target p.delta
    (by have := p.args.above; unfold touched scratch SpanAt; intros; omega)
  obtain ⟨u,r,walk⟩ := unpackRestore layout endState p.safe
  exact ⟨u,⟨by rw [r.mem]; exact r,r.mem.symm ▸ p.total⟩,r.mem,walk⟩

theorem Position.compare (p : Position s t i) (cmp : HighStrcmp) (w : Pushed t u 0xe0 (pcAt j))
    (call : CertStep t u) (safe : SafeReturn (pcAt j))
    (target : (pcAt j).toNat < memoryLimit σ)
    (left : CText t.external (gpr t 7) xs) (right : CName n ys) (arg : gpr t 6 = pcAt n) :
    ∃ v, Position s v j ∧ Changed t.external v.external (nested s) ∧
      (dword v 0 = 0 ↔ xs = ys) ∧ ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨low,high⟩ := p.args.room
  have := p.args.depth
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (nested s) :=
    (init.widen (by unfold SpanAt nested; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt nested; intros; omega))
  have retaddr : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have layout := libLayout room ok (by rw [retaddr]; exact target) Ulib.strcmpFound
  have src : ∀ t' : X86.State σ, t'.external = libSpill u →
      ToolsArgs.CStringAt t' (gpr u 7) xs ∧ ToolsArgs.CStringAt t' (gpr u 6) ys := by
    intro t' mem
    rw [w.keep 7 (by decide),w.keep 6 (by decide)]
    have live : Loaded t'.external := mem.symm ▸ d.live p.loaded
    have one {x : Word} {bs : Bytes} (input : CText t.external x bs) : ToolsArgs.CStringAt t' x bs := by
      have := input.lo
      have := input.hi
      exact ⟨live.bytes (mem.symm ▸ d.bytes input.bytes
        (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by unfold nested; simp only [List.length_append,List.length_cons,List.length_nil]; intros; omega))
        (.inr (.inr (.inl (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)))),input.clean⟩
    rw [arg]
    have ro : Constants t'.external :=
      mem.symm ▸ p.constants.move d (by unfold nested; intros; omega)
    exact ⟨one left,ro.string right.pin right.clean⟩
  obtain ⟨v,r,ret,walk,result⟩ := cmp (s := u) (by rw [retaddr]; exact safe)
    ⟨w.ready,w.rip,p.wide,ok.code Ulib.strcmpFound⟩ layout src
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (nested s) := ret.mem.symm ▸ d
  have path := p.cert.join (.cons call (Transport.DecoderScope.ofLow ret.path walk))
  refine ⟨v,⟨⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,
    path.forget,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_⟩,p.safe,path⟩,ch,by rw [dword,ret.value,low32]; exact result,saved⟩
  · intro j h; left; unfold scratch; unfold nested at h; omega
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]

theorem Position.memset (p : Position s t 0x443a)
    (dest : gpr t 7 = gpr s 6) (zero : gpr t 6 = 0) (sz : gpr t 2 = 80) :
    ∃ v, Position s v 0x443f ∧ Resident v.external (gpr s 6) zeros ∧
      Changed t.external v.external (fun j => nested s j ∨ SpanAt (gpr s 6) 80 j) ∧
      ∀ r ∈ preserved, gpr v r = gpr t r := by
  obtain ⟨u,w,call⟩ := x443a p.site p.pushRoom
  obtain ⟨low,high⟩ := p.args.room
  have := p.args.depth
  have := p.spNat
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have room : Room u := by unfold Room; omega
  have init : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ok := init.live p.loaded
  have := room.push
  have d : Changed t.external (libSpill u) (nested s) :=
    (init.widen (by unfold SpanAt nested; intros; omega)).trans
      ((spill room).widen (by unfold SpanAt nested; intros; omega))
  have retaddr : stackTop u = pcAt 0x443f := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  have dst : gpr u 7 = gpr s 6 := (w.keep 7 (by decide)).trans dest
  have := p.args.above
  have := p.args.top
  have := congrArg BitVec.toNat dst
  have len : zeros.length = 80 := by rw [zeros,List.length_replicate]
  have out : Dest u zeros.length := ⟨.inr (.inl (by omega)),by omega,.inr (by omega)⟩
  have layout := writeLayout room ok
    (by rw [retaddr]; exact Nat.lt_of_lt_of_le (by decide) p.wide) Ulib.memsetFound out
  obtain ⟨v,ret,walk⟩ := certMemsetRet ⟨w.ready,w.rip,p.wide,ok.code Ulib.memsetFound⟩ layout
    (by
      intro b member
      have eqb : b = 0 := (List.mem_replicate.mp member).2
      rw [eqb,octet,w.keep 6 (by decide),zero]; rfl)
    (by rw [w.keep 2 (by decide),sz,len]; rfl) (by omega) (by rw [retaddr]; decide)
  have saved : ∀ r ∈ preserved, gpr v r = gpr t r := by
    intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (ret.saved _ hr).trans (w.keep _ (by simpa using ne))
  have ch : Changed t.external v.external (fun j => nested s j ∨ SpanAt (gpr s 6) 80 j) := by
    rw [ret.mem]
    refine (d.widen (fun _ h => .inl h)).trans ((prefixChange out _ (Nat.le_refl _)).widen ?_)
    rw [dst,len]
    exact fun _ h => .inr h
  have path := p.cert.join (.cons call (Transport.DecoderScope.ofLow ret.path walk))
  refine ⟨v,⟨⟨p.args,ret.ready,ret.rip.trans retaddr,p.wide,
    path.forget,p.delta.trans (ch.widen ?_),
    (saved 5 (by decide)).trans p.bp,?_⟩,p.safe,path⟩,?_,ch,saved⟩
  · intro j h; exact h.imp_left (by unfold nested scratch; intros; omega)
  · rw [ret.sp,w.sp,pushAddr,BitVec.sub_add_cancel,p.sp]
  · rw [ret.mem,← dst]; exact fullBytes room ok out

end JobChannel.HTTPS.Agent.ServiceElf.Decode.Fields.Certified
