import Kernel.Proofs.HighCopyIngressNetRxStamp

namespace Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees
open StackCopy (mxField mxField_rfl)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000

def additional (pc : Addr) : Bool :=
  (pc == 0x205970 || pc == 0x205db0) || pc == 0x208280

def entry (pc : Addr) : Bool :=
  pc == 0x205b90 || additional pc

structure Stamp (B : Prop) (pc : Addr) (op : Form) : Prop where
  copy : pc = 0x205b90 → B
  close : pc = KernelLinkMap.pinned.execCloexecPc → B
  book : (fun s => mxField (op.book s)) = mxField
  extra : additional pc = true → B

theorem Stamp.entry {B : Prop} {pc : Addr} {op : Form} (s : Stamp B pc op)
    (hit : CopyRoute.entry pc = true) : B := by
  rw [CopyRoute.entry,Bool.or_eq_true] at hit
  exact hit.elim (fun eq => s.copy (beq_iff_eq.mp eq)) s.extra

theorem Stamp.mx {B : Prop} {pc : Addr} {op : Form} (s : Stamp B pc op)
    (t : X86.State Unit) : (op.book t).MXCSR = t.MXCSR := congrFun s.book t

structure Away (pc : Addr) (op : Form) : Prop where
  site : SlotModel.Site pc op
  other : Stamp False pc op

theorem Away.fixed {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (check : (pc == (0x205b90 : Addr)) = false)
    (skip : (pc == KernelLinkMap.pinned.execCloexecPc) = false)
    (book : (fun s => mxField (op.book s)) = mxField)
    (extra : additional pc = false) : Away pc op :=
  ⟨site,beq_eq_false_iff_ne.mp check,beq_eq_false_iff_ne.mp skip,book,
    fun hit => Bool.false_ne_true (extra.symm.trans hit)⟩

theorem Away.opcode {pc : Addr} {op : Form} (site : SlotModel.Site pc op)
    (check : (op.bytes[0]?.getD 0x55 == 0x55) = false)
    (book : (fun s => mxField (op.book s)) = mxField) : Away pc op := by
  have first : (match op.bytes with | b :: _ => b != 0x55 | [] => false) = true := by
    cases hb : op.bytes with
    | nil => simp [hb] at check
    | cons b rest => simpa [hb] using check
  refine ⟨site,(Route.Away.opcode site check).other,(StackCopy.tame_auto site first book).1,
    book,?_⟩
  intro extra
  have pin : pinnedByte (pc.toNat - 0x1ff000 + 0) = 0x55 := by
    simp only [additional,Bool.or_eq_true,beq_iff_eq] at extra
    rcases extra with (rfl | rfl) | rfl <;> decide +kernel
  have ne : 0 < op.bytes.length := by
    cases h : op.bytes with
    | nil => simp [h] at check
    | cons => exact Nat.succ_pos _
  have k := congrArg (fun bs : List UInt8 => bs[0]?) site.bytes.2.2
  rw [List.getElem?_map,List.getElem?_eq_getElem (by simpa using ne :
    0 < (List.range op.bytes.length).length),List.getElem_range,Option.map_some] at k
  have same : op.bytes[0]? = some 0x55 := k.symm.trans (congrArg some pin)
  simp [same] at check

inductive Cert : Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Cert 0 x Q
  | step {n x Q pc op} : Away pc op → x.pc = pc → op.guard x →
      (∀ sample, Allowed (op.eval x sample).write) →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Cert (n+1) x Q

section
variable {x : View} {Q R : View → Prop} {n k : Nat}

theorem Cert.bind (h : Cert n x Q)
    (next : ∀ y, Q y → Cert k y R) : Cert (n+k) x R := by
  induction h with
  | done h => rw [Nat.zero_add]; exact next _ h
  | step site ip g allowed _ ih =>
    rw [Nat.succ_add]
    exact .step site ip g allowed fun sample => ih sample next

theorem Cert.weaken (h : Cert n x Q) (f : ∀ y, Q y → R y) :
    Cert n x R := h.bind (k := 0) fun y hy => .done (f y hy)

end

inductive Start : Nat → View → (View → Prop) → Prop
  | step {n x Q pc op} : SlotModel.Site pc op → Stamp True pc op → x.pc = pc → op.guard x →
      (∀ sample, Allowed (op.eval x sample).write) →
      (∀ sample, Cert n ((op.eval x sample).apply x) Q) → Start (n+1) x Q

theorem Start.bind {x : View} {Q R : View → Prop} {n k : Nat} (h : Start n x Q)
    (next : ∀ y, Q y → Cert k y R) : Start (n+k) x R := by
  cases h with
  | step site stamp ip g allowed tail =>
    rw [Nat.succ_add]
    exact .step site stamp ip g allowed fun sample => (tail sample).bind next

theorem Start.push {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {r : UInt8}
    (site : SlotModel.Site pc (SlotModel.Form.push r)) (ip : x.pc = pc)
    (g : Inside Workspace (x.sp-8) 8)
    (tail : ∀ sample, Cert n (((SlotModel.Form.push r).eval x sample).apply x) Q) : Start (n+1) x Q :=
  .step site ⟨fun _ => trivial,fun _ => trivial,mxField_rfl,fun _ => trivial⟩ ip
    (g.mono fun _ => Workspace.slot) (fun _ => g) tail

open Kernel.Proofs.Direct.SlotModel.StackOnly.HighCert (Recorded)
namespace HighCert
inductive Track (D : Addr → Prop) (J : Addr → UInt8 → Prop) :
    Nat → View → (View → Prop) → Prop
  | done {x Q} : Q x → Track D J 0 x Q
  | step {n x Q} {pc : Addr} {op : Form} : Stamp False pc op →
      SlotModel.HighCert.Origin D J x pc op → x.pc = pc → op.guard x →
      Recorded J x op → (∀ sample, Track D J n ((op.eval x sample).apply x) Q) →
      Track D J (n+1) x Q

theorem Track.memory {D : Addr → Prop} {J : Addr → UInt8 → Prop}
    {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (check : (pc == (0x205b90 : Addr)) = false)
    (skip : (pc == KernelLinkMap.pinned.execCloexecPc) = false)
    (book : (fun s => mxField (op.book s)) = mxField)
    (extra : additional pc = false)
    (site : SlotModel.HighCert.Site D pc op) (ip : x.pc = pc) (g : op.guard x)
    (log : Recorded J x op) (cont : ∀ sample, Track D J n ((op.eval x sample).apply x) Q) :
    Track D J (n+1) x Q :=
  .step ⟨beq_eq_false_iff_ne.mp check,beq_eq_false_iff_ne.mp skip,book,
      fun hit => Bool.false_ne_true (extra.symm.trans hit)⟩
    (.memory site (fun sample p v hit low =>
      log sample p v hit fun stk => low stk.slot)) ip g log cont

variable {D : Addr → Prop} {n k : Nat} {x : View} {J : Addr → UInt8 → Prop} {Q R : View → Prop}

theorem Track.ofDirect (h : Cert n x Q) : Track D J n x Q := by
  induction h with
  | done p => exact .done p
  | step site ip g ok _ ih =>
    exact .step site.other (.direct site.site) ip g (fun sample _ _ hit low => (low ((ok sample).dest hit)).elim) ih

theorem Track.bind (h : Track D J n x Q) (next : ∀ y, Q y → Track D J k y R) :
    Track D J (n+k) x R := by
  induction h with
  | done p => rw [Nat.zero_add]; exact next _ p
  | step other site ip g log _ ih =>
    rw [Nat.succ_add]
    exact .step other site ip g log fun sample => ih sample next

end HighCert

open Lean Elab Command
private def oldRoute := `Kernel.Proofs.Direct.SlotModel.StackOnly.Route
private def newRoute := `Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute

private def stamped (env : Environment) (x : Expr) : Option Expr := do
  let book := mkConst ``StackCopy.mxField_rfl
  let skip := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.false)
  if x.isAppOfArity ``Route.Away.fixed 4 then
    return mkApp3 (mkAppN (mkConst ``Away.fixed) x.getAppArgs) skip book skip
  if x.isAppOfArity ``Route.Away.opcode 4 then
    return mkApp (mkAppN (mkConst ``Away.opcode) x.getAppArgs) book
  if x.isAppOfArity ``Route.HighCert.Track.memory 8 then
    return mkApp3 (mkAppN (mkConst ``HighCert.Track.memory) x.getAppArgs) skip book skip
  let .const n us := x | none
  guard (oldRoute.isPrefixOf n)
  let dst := n.replacePrefix oldRoute newRoute
  guard (env.contains dst)
  return mkConst dst us

elab "network_copy_rule " id:ident : command => do
  let env ← getEnv
  let src := oldRoute ++ id.getId
  let dst := newRoute ++ id.getId
  let some (.thmInfo d) := env.find? src | throwError "Expected a route theorem at {src}"
  let type := d.type.replace (stamped env)
  let value := d.value.replace (stamped env)
  liftCoreM (addDecl (.thmDecl { name := dst, type, value, levelParams := d.levelParams }))

end Kernel.Proofs.Direct.SlotModel.StackOnly.CopyRoute
