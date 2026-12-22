import Harness.Proofs.ServiceDecodePartsFrame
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

variable {items : List Item} {item : Item} {num : Nat}

structure Invoke (t u : X86.State σ) (target ret : Nat) : Prop
    extends Pushed t u target (pcAt ret) where
  args : CalleeArgs u
  constants : Constants u.external
  wide : 0x100100000 ≤ memoryLimit σ
  diff : Changed t.external u.external (Spills t 1)
  spNat : (stackPtr u).toNat = (stackPtr t).toNat - 8
  depth : 0x103ef1070 ≤ (stackPtr u).toNat

structure After (t u : X86.State σ) (ret : Nat) (v : Word) : Prop where
  path : Walk t u
  ready : ReadyToStep u
  rip : u.RIP = pcAt ret
  saved : ∀ r ∈ preserved, gpr u r = gpr t r
  sp : stackPtr u = stackPtr t
  result : gpr u 0 = v

theorem Invoke.site (w : Invoke t u i j) (pin : c.found image) : Binary.Site c u i :=
  ⟨w.ready,w.rip,w.wide,w.args.loaded.code pin⟩

theorem Invoke.back {v : X86.State σ} (w : Invoke t u i j)
    (done : Back u v v.external x) : After t v j x := by
  have ret : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  refine ⟨(walk_one w.step).join done.path,done.ready,done.rip.trans ret,?_,?_,done.value⟩
  · intro r hr
    have ne : r ≠ 4 := (show ∀ r ∈ preserved, r ≠ 4 by decide) _ hr
    exact (done.saved _ hr).trans (w.keep _ (by simpa using ne))
  · rw [done.sp,w.sp,pushAddr,BitVec.sub_add_cancel]

theorem Invoke.init [Separate σ] (w : Pushed t u i (pcAt j)) (ok : Loaded t.external)
    (ro : Constants t.external) (wide : 0x100100000 ≤ memoryLimit σ)
    (target : (pcAt j).toNat < memoryLimit σ)
    (depth : 0x103ef1078 ≤ (stackPtr t).toNat) (top : (stackPtr t).toNat ≤ 0x103ff0000) :
    Invoke t u i j := by
  have eq : (pushAddr t).toNat = (stackPtr t).toNat-8 := sub_nat (by change 8 ≤ _; omega)
  have := congrArg BitVec.toNat w.sp
  have d : Changed t.external u.external (SpanAt (pushAddr t) 8) := by
    rw [w.mem]; exact change _ _ _ (by omega)
  have ret : stackTop u = pcAt j := by
    change memLoad u.external (stackPtr u) 64 = _
    rw [w.sp,w.slot]
  exact ⟨w,⟨d.live ok,by unfold FrameRoom; omega,by rw [ret]; exact target⟩,
    ro.move d (by unfold SpanAt; intros; omega),wide,d.widen (by unfold SpanAt Spills; intros; omega),
    by omega,by omega⟩

namespace Parts
variable [Separate σ]

theorem At.invoke (p : At s t ancestor pc) (w : Pushed t u i (pcAt j))
    (ret : (pcAt j).toNat < memoryLimit σ) : Invoke t u i j := by
  have := p.args.depth
  have := p.args.room.2
  have := p.spNat
  exact Invoke.init w p.loaded p.constants p.wide ret (by omega) (by omega)

omit [Separate σ] in
theorem At.after (p : At s t ancestor pc) (r : After t u j x)
    (d : Changed t.external u.external P) (off : ∀ l, P l → touched s ancestor l) :
    At s u ancestor j :=
  ⟨p.args,r.ready,r.rip,p.wide,p.path.join r.path,p.delta.trans (d.widen off),
    (r.saved 5 (by decide)).trans p.bp,r.sp.trans p.sp⟩

omit [Separate σ] in
theorem At.nest (p : At s t ancestor pc) {v : X86.State σ} (w : Invoke t u i j)
    (d : Changed u.external v.external (Spills u k)) (hk : k ≤ 13) :
    Changed t.external v.external (nested s) := by
  have := p.spNat
  have := w.spNat
  have := p.args.depth
  exact (w.diff.widen (by unfold Spills nested; intros; omega)).trans
    (d.widen (by unfold Spills nested; intros; omega))

omit [Separate σ] in
theorem At.afterNested (p : At s t ancestor pc) (r : After t u j x)
    (d : Changed t.external u.external (nested s)) : At s u ancestor j :=
  p.after r d (by intro l hl; left; unfold nested at hl; unfold scratch; omega)

theorem At.localRead (p : At s t ancestor pc) (k : Nat) (le : k ≤ 144) :
    DataReadable t (gpr t 5 + (-BitVec.ofNat 64 k)) 8 := by
  rw [p.frame]; exact p.loaded.read (p.args.area k le)

theorem At.read32 (p : At s t ancestor pc) (k : Nat) (le : k ≤ 144) :
    DataReadable t (gpr t 5 + (-BitVec.ofNat 64 k)) 4 := by
  have h := p.args.area k le
  rw [p.frame]
  exact p.loaded.read (by unfold Area at *; omega)

omit [Separate σ] in
theorem At.away (p : At s t ancestor pc) : TableAway (writes s ancestor) := by
  have := p.args.depth
  have := p.args.parent.depth
  unfold TableAway writes Spills BatchArea
  intros; omega

end Parts
end JobChannel.HTTPS.Agent.ServiceElf.Decode
