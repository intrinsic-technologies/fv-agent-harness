import Harness.Proofs.FaultOps
import Harness.Proofs.RamfsStringFrame
import Harness.Proofs.HybridLeaf
import Harness.Proofs.FdConfinement
import Harness.Proofs.CopyLocals

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
set_option backward.isDefEq.lazyWhnfCore true
namespace JobChannel.HTTPS.Agent.Low
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Harness.Proofs.KernelSupport.Paging Harness.Proofs.KernelSupport.LifterPaging Harness.Proofs.KernelSupport.KernelRamModel
open scoped X86.Runtime.Syntax
open X86.Machine.Bindings.PhysicalAccess
open Harness.Spec.Runtime Kernel.Spec.PinnedKernel Kernel.Spec.Guarantees Kernel.Spec.World
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.Execution
open Device X86Proofs.VM Loop
namespace RamfsPath
open _root_.JobChannel.HTTPS.Agent.Low.Direct (Flow StackPart Protected)
open Channel
variable {r : KernelRun} {k l : Nat} {root ret sp p q a : Word} {P : Word → Prop}
open Transfer
variable {who : Fin 16} {src dst : Word} {i n : Nat}

variable {m m' : Ram} {entry : Nat}

structure CharPages (m : Ram) (who : Fin 16) (src : Word) (n : Nat) : Prop where
  row : BulkRow who m
  table : ∀ i < n, Hybrid.window who (src + num i).toNat →
    Backed m (Hybrid.entryAddr who (src + num i).toNat) 8
  user : ∀ i < n, ∀ x, translateChar m who (src + num i) = some x → Direct.Upper m x

theorem CharPages.moveLayout (a : CharPages m who src n)
    (low : ∀ x : Word, x.toNat < 0x20d210 → m'[x]? = m[x]?) (hi : High m' m) :
    CharPages m' who src n := by
  have size := a.row.sizeWord.keep low
  refine ⟨⟨a.row.toRow.preserveLow low,size.size,size.read⟩,?_,?_⟩
  · intro i lt hv
    have rd := a.table i lt hv
    exact ⟨rd.lo,rd.hi,fun b hb => by
      rw [hi _ (remoteCell who (src + num i) hv b hb)]
      exact rd.live b hb⟩
  · intro i lt x e
    rw [charMove hi] at e
    have u := a.user i lt x e
    exact ⟨u.lo,u.hi,by rw [hi _ (.inr u.lo)]; exact u.live⟩

theorem CharPages.move (a : CharPages m who src n)
    (low : ∀ x : Word, x.toNat < 0x220000 → m'[x]? = m[x]?) (hi : High m' m) :
    CharPages m' who src n :=
  a.moveLayout (fun x hx => low x (by omega)) hi

theorem CharPages.same (a : CharPages m who src n) (hi : High m' m) (lt : i < n) :
    userChar m' who (src + num i) = userChar m who (src + num i) := by
  unfold userChar
  rw [charMove hi]
  cases e : translateChar m who (src + num i) with
  | none => rfl
  | some x =>
    have u := a.user i lt x e
    simp only [Option.map_some]
    apply congrArg some
    apply memLoad_eq_of_bytes
    intro j hj
    rw [show j = 0 by omega,show x + BitVec.ofNat 64 0 = x by simp]
    exact hi _ (.inr u.lo)

private theorem Prefix.keep (a : Prefix m (r.state k).cpu.external who src dst i)
    (d : StringArea m dst n) (bound : i ≤ n) (f : Flow r k l P)
    (off : ∀ t < i, ¬ P (dst + num t)) :
    Prefix m (r.state l).cpu.external who src dst i := by
  intro t lt
  obtain ⟨x,read,nz,out⟩ := a t lt
  refine ⟨x,read,nz,?_⟩
  have z := d.addr (i := t) (by omega)
  have top := d.hi
  rw [flowMemLoadEq f _ _ (by omega) (fun y hy => by
    rw [show y = 0 by omega,show dst + num t + BitVec.ofNat 64 0 = dst + num t by simp]
    exact off t lt),out]

private theorem Prefix.still (a : Prefix m (r.state k).cpu.external who src dst i)
    (d : StringArea m dst n) (bound : i ≤ n) (f : Still r k l) :
    Prefix m (r.state l).cpu.external who src dst i :=
  a.keep d bound (P := fun _ => False) (.plain f) (fun _ _ => id)

private theorem StringReply.still {count : Nat} {rv : Word}
    (a : StringReply m (r.state k).cpu.external who src dst n count rv)
    (d : StringArea m dst n) (f : Still r k l) :
    StringReply m (r.state l).cpu.external who src dst n count rv := by
  cases a with
  | @done i lt pref at0 out =>
    have bound := d.addr lt
    have hi := d.hi
    exact .done lt (pref.still d (by omega) f) at0 ((stillMemLoadEq f _ 8 (by omega)).trans out)
  | fault lt pref rd => exact .fault lt (pref.still d (by omega) f) rd
  | exhausted pref => exact .exhausted (pref.still d (by omega) f)

def StrMask (sp dst : Word) (count : Nat) (x : Word) : Prop :=
  StackPart sp x ∨ RangeMask dst count x

private theorem maskHigh (d : StringArea m dst n) (bound : i ≤ n)
    (lim : sp.toNat ≤ 0x1600000) (g : Flow r k l (StrMask sp dst i)) : Held r k l := by
  refine ⟨?_,g.fixed⟩
  intro x hx
  refine g.frame x (.inr hx) ?_
  have := d.hi
  unfold remoteByte at hx
  unfold StrMask StackPart RangeMask
  omega

private theorem maskAbove (d : StringArea m dst n) (bound : i ≤ n) (lo : 0x1200000 ≤ sp.toNat)
    (g : Flow r k l (StrMask sp dst i)) :
    Pipes.Above (r.state l).cpu.external (r.state k).cpu.external sp := by
  intro x ge hi
  refine g.frame x (.inl hi) ?_
  have := d.hi
  unfold StrMask StackPart RangeMask
  omega

private theorem extendMask (d : StringArea m dst n) (lt : i < n)
    (g : Flow r entry k (StrMask sp dst i)) (f : Flow r k l (fun x => x = dst + num i)) :
    Flow r entry l (StrMask sp dst (i+1)) := by
  refine (g.allow ?_).trans (f.allow ?_)
  · rintro x (stack | ⟨lo,hi⟩)
    · exact .inl stack
    · exact .inr ⟨lo,Nat.lt_succ_of_lt hi⟩
  · intro x h
    subst x
    have := d.addr lt
    right
    unfold RangeMask
    omega

private theorem translate (o : Ordinary r) (h : Reached r k root 0x205df0)
    (map : Direct.Mapped r k root) (c : StringCopy.Cursor r k sp who src n i)
    (top : Contains (r.state k).cpu.external sp dst)
    (room : Space (r.state k).cpu.external sp 2)
    (pages : CharPages (r.state k).cpu.external who src n) (lt : i < n) :
    ∃ l, Reached r l root 0x205dfc ∧ StringCopy.Cursor r l sp who src n i ∧
      Flow r k l (StackPart sp) ∧ reg (stage r l) 0 =
        (translateChar (r.state l).cpu.external who (src + num i)).getD 0 := by
  have call := StringCopy.invoke o h map c top room
  have limit := top.hi
  have pg := pages.move (fun x hx => (stackStatic call.flow).frame x (by omega))
    (stackHigh call.flow (by omega)).ram
  obtain ⟨l,back,ans,fl⟩ := Transfer.translate_leaf (who := who) o call.dest call.ptr
    call.ret call.room (by decide) call.di call.si pg.row (pg.table i lt)
  have bound := StringCopy.under room.fst
  have sub : Flow r (k+3) l (StackPart sp) :=
    fl.allow fun _ a => ⟨a.1,by have := a.2; omega⟩
  refine ⟨l,back.dest,call.cursor back,call.flow.trans sub,?_⟩
  rw [charMove (stackHigh sub (by omega)).ram]
  exact ans

private structure Complete (r : KernelRun) (entry l : Nat) (root sp : Word)
    (m : Ram) (who : Fin 16) (src dst : Word) (n : Nat) : Prop where
  dest : Reached r l root 0x205e64
  ptr : reg (stage r l) 4 = sp
  reply : ∃ count ≤ n, Flow r entry l (StrMask sp dst count) ∧
    StringReply m (r.state l).cpu.external who src dst n count (reg (stage r l) 0)

private theorem walkChars {k i : Nat} (o : Ordinary r) (map : Direct.Mapped r entry root)
    (a : CharPages m who src n) (d : StringArea m dst n)
    (buf : StringArea (r.state entry).cpu.external dst n)
    (pages : CharPages (r.state entry).cpu.external who src n)
    (hi : High (r.state entry).cpu.external m)
    (top : Contains (r.state entry).cpu.external sp dst)
    (room : Space (r.state entry).cpu.external sp 2)
    (h : Reached r k root 0x205df0) (c : StringCopy.Cursor r k sp who src n i)
    (g : Flow r entry k (StrMask sp dst i))
    (pref : Prefix m (r.state k).cpu.external who src dst i)
    (lt : i < n) :
    ∃ l, Complete r entry l root sp m who src dst n := by
  have lim := top.hi
  have bd := d.hi
  have stable {t : Nat} (f : Flow r entry t (StrMask sp dst i)) :
      CharPages (r.state t).cpu.external who src n :=
    pages.moveLayout (fun x hx => f.frame x (.inl (by omega)) (by
      have := d.lo; unfold StrMask StackPart RangeMask; omega))
      (maskHigh d (by omega) (by omega) f).ram
  have current := maskHigh d (by omega) (by omega) g
  have cell := top.above (Nat.le_refl _) (maskAbove d (by omega) top.lo g)
  obtain ⟨t,after,cur,st,ax⟩ := translate o h (map.keep current) c cell
    (room.move fun _ => g.cell) (stable g) lt
  have f := g.trans (st.allow fun _ m => Or.inl m)
  have saved := maskHigh d (by omega) (by omega) f
  have same := a.same (saved.ram.trans hi) lt
  have prior := pref.keep d (by omega) st (by
    intro j hj hit
    have := d.addr (i := j) (by omega)
    have := hit.1
    omega)
  cases e : translateChar (r.state t).cpu.external who (src + num i) with
  | none =>
    rw [e] at ax
    obtain ⟨l,last,ptr,rv,frame⟩ := StringCopy.fault o after (map.keep saved) ax
    refine ⟨l,last,ptr.trans cur.ptr,i,Nat.le_of_lt lt,
      f.trans (frame.allow fun _ bad => bad.elim),?_⟩
    rw [rv]
    exact .fault lt (prior.keep d (by omega) frame (fun _ _ => id))
      (same.symm.trans (by rw [userChar,e]; rfl))
  | some pa =>
    rw [e] at ax
    have pg := stable f
    have localCell := top.above (Nat.le_refl _) (maskAbove d (by omega) top.lo f)
    have rd := StringCopy.readArea o after (map.keep saved) cur localCell (buf.move f)
      lt ax (pg.user i lt pa e)
    have ap := extendMask d lt f rd.flow
    have progress := maskHigh d lt (by omega) ap
    obtain ⟨l,quiet,ptr,status⟩ := StringCopy.advance o rd.dest (map.keep progress)
      rd.cursor rd.value lt (by omega)
    have out := ap.trans (quiet.allow fun _ bad => bad.elim)
    have last := rd.flow.trans (quiet.allow fun _ bad => bad.elim)
    have pr := prior.keep d (by omega) last (by
      intro j hj eq
      have x := d.addr (i := j) (by omega)
      have y := d.addr lt
      rw [eq] at x
      omega)
    let val := memLoad (r.state t).cpu.external pa 8
    have valIn : userChar m who (src + num i) = some val :=
      same.symm.trans (by rw [userChar,e]; rfl)
    have valOut : memLoad (r.state l).cpu.external (dst + num i) 8 = val :=
      (flowMemLoadEq quiet _ _ (by rw [d.addr lt]; omega) (fun _ _ => id)).trans rd.out
    rcases status with ⟨zero,done,ans⟩ | ⟨ne,more⟩
    · refine ⟨l,done,ptr,i+1,lt,out,?_⟩
      rw [ans]
      exact .done lt pr (valIn.trans (congrArg some zero)) (valOut.trans zero)
    have pr' : Prefix m (r.state l).cpu.external who src dst (i+1) := by
      intro j hj
      by_cases eq : j = i
      · subst j; exact ⟨val,valIn,ne,valOut⟩
      · exact pr j (by omega)
    rcases more with ⟨eq,done,ans⟩ | ⟨next,again,cursor⟩
    · refine ⟨l,done,ptr,i+1,lt,out,?_⟩
      rw [ans,eq]
      rw [eq] at pr'
      exact .exhausted pr'
    · exact walkChars o map a d buf pages hi top room again cursor out pr' next
termination_by n - i
decreasing_by omega

theorem copy_str_from_user_area (o : Ordinary r)
    (a : AtCall r k root 0x205db0 ret sp (Roles.procAddr who) dst src (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 9)
    (map : Direct.Mapped r k root) (pages : CharPages (r.state k).cpu.external who src n)
    (d : StringArea (r.state k).cpu.external dst n) :
    ∃ l count, count ≤ n ∧
      SyscallResult r k l root ret sp (reg (stage r l) 0) (StrMask sp dst count) ∧
      StringReply (r.state k).cpu.external (r.state l).cpu.external who src dst n count
        (reg (stage r l) 0) := by
  have cap := d.hi
  obtain ⟨j,z⟩ := StringCopy.prepare o a low room map (by omega)
  have hi := stackHigh z.flow (by have := a.cell.hi; omega)
  have sub : (StringCopy.localSp sp).toNat + 8 ≤ (sp-48).toNat :=
    StringCopy.under z.frame.localCell.toCell
  have result : ∃ l, Complete r j l root (StringCopy.localSp sp)
      (r.state k).cpu.external who src dst n := by
    rcases z.path with ⟨empty,hd,ax⟩ | ⟨pos,hd,cursor⟩
    · refine ⟨j,hd,z.ptr,0,by omega,.refl,?_⟩
      rw [ax,empty]
      exact .exhausted fun _ h => by omega
    · exact walkChars o (map.keep hi) pages d (d.move z.flow)
        (pages.move (fun x hx => (stackStatic z.flow).frame x (by omega)) hi.ram)
        hi.ram z.frame.localCell z.frame.room hd cursor .refl (fun _ lt => by omega) pos
  obtain ⟨l,end'⟩ := result
  obtain ⟨count,bound,fl,reply⟩ := end'.reply
  have safe := maskAbove d bound z.frame.localCell.lo fl
  have back := z.frame.restore o end'.dest end'.ptr low (fun x ge lim => safe x (by omega) lim)
  have body : Flow r j l (StrMask sp dst count) := by
    have upper := z.frame.bound
    exact fl.allow fun _ h => h.elim (fun st => .inl ⟨st.1,by have := st.2; omega⟩) Or.inr
  refine ⟨_,count,bound,⟨back.dest,by rw [back.ptr,a.ptr],rfl,back.saved,
    ((z.flow.allow fun _ st => Or.inl st).trans body).trans (.plain back.steps)⟩,?_⟩
  rw [back.answer]
  exact reply.still d back.steps

theorem copy_str_from_user (o : Ordinary r)
    (a : AtCall r k root 0x205db0 ret sp (Roles.procAddr who) dst src (num n))
    (low : ret.toNat < 2^32) (room : Space (r.state k).cpu.external sp 9)
    (map : Direct.Mapped r k root) (pages : CharPages (r.state k).cpu.external who src n)
    (d : CharBuffer (r.state k).cpu.external dst n) :
    ∃ l count, count ≤ n ∧
      SyscallResult r k l root ret sp (reg (stage r l) 0) (StrMask sp dst count) ∧
      StringReply (r.state k).cpu.external (r.state l).cpu.external who src dst n count
        (reg (stage r l) 0) :=
  copy_str_from_user_area o a low room map pages d.area

end RamfsPath
end JobChannel.HTTPS.Agent.Low
