import Kernel.Proofs.PrepNmiIdtOps
import Kernel.Proofs.PrepJoinEarly

namespace Kernel.Proofs.Direct.PrepNmi.Idt
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open scoped X86.Machine.Hardware Kernel.Proofs.Direct.PrepRam X86.Runtime.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem put_rsp (x : View) (r : BitVec 5) (v : Addr) (hr : r ≠ 4) :
    (x.put r v)[4] = x.regs[4] := by
  have ne : r.toNat ≠ 4 := fun h => hr (BitVec.eq_of_toNat_eq h)
  simp [View.put,ne]

theorem read_site (v : Fin 32) : PrepJoin.Early.Site 0x20026d (load v) :=
  ⟨load_run v,by decide,⟨8,.load,fun _ => false,rfl⟩,by prep_upper,
    fun x _ => put_rsp x 0 _ (by decide),
    PrepJoin.Early.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by prep_df⟩

theorem write_site (v : Fin 32) (b : Bool) : PrepJoin.Early.Site (storePc b) (store v b) :=
  ⟨store_run v b,by cases b <;> decide,⟨7,.store,fun _ => false,rfl⟩,by prep_upper,
    fun _ _ => rfl,PrepJoin.Early.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by prep_df⟩

theorem patch_site : PrepJoin.Early.Site 0x2002d7 patch :=
  ⟨patch_run,by decide,⟨8,.store,fun _ => false,rfl⟩,by prep_upper,
    fun _ _ => rfl,PrepJoin.Early.local_of_mem (fun _ _ _ g => ⟨g,fun _ => rfl⟩),by prep_df⟩

inductive Chain : View → (View → Prop) → Prop
  | done {x Q} : Q x → Chain x Q
  | step {x Q pc op} : PrepJoin.Early.Site pc op → x.pc = pc → op.guard x →
      (∀ q, inText (op.eval x q).pc ∧ PrepJoin.Early.Allowed (op.eval x q).write) →
      (∀ q, Chain ((op.eval x q).apply x) Q) → Chain x Q

variable {x : View} {Q R : View → Prop} {op : Form} {pc target : Addr}

theorem Chain.bind (h : Chain x Q) (k : ∀ y, Q y → Chain y R) : Chain x R := by
  induction h with
  | done h => exact k _ h
  | step site ip g valid _ ih => exact .step site ip g valid fun q => ih q k

theorem Chain.map (h : Chain x Q) (f : ∀ y, Q y → R y) : Chain x R :=
  h.bind fun y hy => .done (f y hy)

def wrote (x : View) (pc : Addr) (r : BitVec 5) (v flags : Addr) : View :=
  ⟨pc,x.put r v,flags,x.ram⟩

theorem wrote_reg (x : View) (pc : Addr) (r : BitVec 5) (v flags : Addr) (i : BitVec 5) :
    (wrote x pc r v flags).reg i = if r = i then v else x.reg i := by
  unfold wrote View.reg View.put
  have eq : r.toNat = i.toNat ↔ r = i := ⟨BitVec.eq_of_toNat_eq,fun h => h ▸ rfl⟩
  simp only [Fin.getElem_fin,Vector.getElem_set,gprIndex,eq]

structure Assign (pc target : Addr) (r : BitVec 5) (f : View → Addr) : Prop where
  issue : ∀ {x : View} {Q : View → Prop}, x.pc = pc →
    (∀ flags, Chain (wrote x target r (f x) flags) Q) → Chain x Q

theorem assign {r : BitVec 5} {f : View → Addr}
    (site : PrepJoin.Early.Site pc op) (dest : inText target) (g : ∀ x, op.guard x)
    (effect : ∀ (regs : Runtime.Array 32 Addr) (flags : Addr) (m : Ram) (q : Sample),
      let y : View := ⟨pc,regs,flags,m⟩
      op.eval y q = ⟨target,y.put r (f y),(op.eval y q).flags,.none⟩) :
    Assign pc target r f := by
  constructor
  rintro ⟨p,rs,fl,m⟩ Q ip next
  change p = pc at ip
  subst p
  refine .step site rfl (g _) (fun q => ?_) (fun q => ?_)
  · rw [effect rs fl m q]
    exact ⟨dest,trivial⟩
  · rw [effect rs fl m q]
    exact next _

end Kernel.Proofs.Direct.PrepNmi.Idt
