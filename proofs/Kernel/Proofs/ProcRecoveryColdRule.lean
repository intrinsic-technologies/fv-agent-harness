import Lean
import Kernel.Proofs.LoaderBoundaryDirectionReport
import Kernel.Proofs.ProcRecoveryLoadStack
import Kernel.Proofs.UserCopyRunBootStack

namespace Kernel.Proofs.Direct.ProcRecovery.Cold
open X86 X86.Machine X86Proofs NicExec
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

def allowed : Write → Prop
  | .none => True
  | .store (n := n) a _ => Inside Workspace.cold a (n / 8)

theorem safe {d : Write} (h : allowed d) : SafeJournal d.journal := by
  cases d with
  | none => exact .nil
  | @store n a v =>
    change Inside Workspace.cold a (n/8) at h
    intro p b mem
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff a p v b).mp mem
    exact (h.byte i hi).2

theorem bound {a : Addr} {n : Nat} (h : Inside Workspace a n)
    (l : 0x62a9dc ≤ a.toNat) : Inside Workspace.cold a n := by
  refine ⟨h.1,h.2.1,fun p lo hi => ⟨h.2.2 p lo hi,?_,?_⟩⟩ <;> omega

theorem Area.ProcRecovery.Load.Caller.stackArea {i : Fin 16} {s src info : Addr} {x : View}
    (h : ProcRecovery.Load.Caller i s src info x) (k len : Nat)
    (small : k ≤ 256) (fit : len ≤ k+16) : Inside Workspace.cold (s-bump k) len := by
  have := h.low
  have := h.below k small
  exact bound (h.stackArea k len small fit) (by omega)

theorem bind {x : View} {Q R : View → Prop} {n m : Nat}
    (h : GuardCert n x Q) (next : ∀ y, Q y → GuardCert m y R) : GuardCert (n+m) x R :=
  h.bind next

theorem call {n : Nat} {Q : View → Prop} {x : View} {pc : Addr} {d : BitVec 32}
    (site : Site pc (Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (push : Inside Workspace.cold (x.sp-8) 8)
    (cont : GuardCert n ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    GuardCert (n+1) x Q := by
  refine .issue site ip ⟨push.mono (fun _ h => h.1),?_⟩ (fun _ => safe (d := .store (x.sp-8) (x.pc+5)) push) fun _ => ?_
  · rw [ip,hd]; exact low
  · change GuardCert n ⟨x.pc+5+d.signExtend 64,x.put 4 (x.sp-8),x.flags,
      memStore x.ram (x.sp-8) (x.pc+5)⟩ Q
    rw [ip,hd,hf]; exact cont

theorem store {n : Nat} {x : View} {Q : View → Prop} {pc : Addr} {op : Form}
    (site : Site pc op) (ip : x.pc = pc) (g : op.guard x)
    (cold : ∀ q, allowed (op.eval x q).write)
    (next : ∀ q, GuardCert n ((op.eval x q).apply x) Q) : GuardCert (n+1) x Q :=
  .issue site ip g (fun q => safe (cold q)) next

namespace Recheck
open Lean Elab Command

private def root := `Kernel.Proofs.Direct
private def src := `Kernel.Proofs.Direct.ProcRecovery
private def dst := `Kernel.Proofs.Direct.ProcRecovery.Cold
private def cert := `Kernel.Proofs.Direct.Cert

private def nameOfProof (n : Name) :=
  if src.isPrefixOf n then n.replacePrefix src dst
  else if root.isPrefixOf n then n.replacePrefix root (dst ++ `Library)
  else dst ++ `Local ++ n

private def owns (n : Name) :=
  (root.isPrefixOf n && !dst.isPrefixOf n) || (`_private.Kernel.Proofs).isPrefixOf n

private def target (env : Environment) (n : Name) : Option Name := do
  guard (owns n)
  if n == cert then return ``GuardCert
  if n == ``Cert.done then return ``GuardCert.done
  if n == ``Cert.bind then return ``Cold.bind
  if n == ``Cert.call then return ``Cold.call
  if n == ``UserCopy.restoreAt then return ``UserCopy.Boot.restoreAt
  guard (env.contains (nameOfProof n))
  return nameOfProof n

private def area (n : Name) := n.replacePrefix root (dst ++ `Area)

private def exposeStore (env : Environment) (e : Expr) : Option Expr := do
  let .const n [] := e | none
  guard ([`Form.store64, `Form.store32, `Form.store32X, `Form.store8X, `Form.storeImm,
    `Form.push, `Form.pushX, `FsRecovery.Fork.storeImm32].any fun name => n == root ++ name)
  let some (.defnInfo decl) := env.find? n | none
  return decl.value

private def cold (env : Environment) (g : Expr) : Expr :=
  let exposed := g.replace (exposeStore env)
  exposed.replace fun t => match t with
    | .const n us =>
      if n == ``Workspace then some (mkConst ``Workspace.cold)
      else if root.isPrefixOf n && env.contains (area n) then
        some (mkConst (area n) us)
      else none
    | _ => none

private def journals (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => Id.run do
    if t.isAppOfArity ``Cert.call 13 then
      let args := t.getAppArgs
      return some (mkAppN (mkConst ``Cold.call) (args.set! 12 (cold env args[12]!)))
    if t.isAppOfArity ``Cert.issue 8 then
      let args := t.getAppArgs
      let g := args[7]!
      let writes := g.getUsedConstants.any fun n => root.isPrefixOf n && env.contains (area n)
      let op := if writes then ``Cold.store else ``GuardCert.issue
      let proof := if writes then (cold env g).liftLooseBVars 0 1 else mkConst ``SafeJournal.nil
      return some (mkApp (mkAppN (mkConst op) args)
        (mkLambda `sample .default (mkConst ``Sample) proof))
    return none

private def renameProof (env : Environment) (e : Expr) : Expr :=
  e.replace fun t => match t with
    | .const n us => (target env n).map fun m => mkConst m us
    | _ => none

private partial def recheck (n : Name) : CoreM Unit := do
  let env ← getEnv
  if !owns n || (target env n).isSome then return
  let some (.thmInfo d) := env.find? n | return
  if !d.type.getUsedConstants.contains cert then return
  for dep in d.value.getUsedConstants do
    if owns dep then recheck dep
  let env ← getEnv
  let type := renameProof env d.type
  let value := renameProof env (journals env d.value)
  try
    addDecl (.thmDecl {name := nameOfProof n, type, value, levelParams := d.levelParams})
  catch ex =>
    throwError "ELF store check failed for {n}\n{ex.toMessageData}"

elab "elf_header_guards" : command => do
  liftCoreM (recheck (root ++ `WordCompare.Elf.accepted))

elab "elf_stack_guard " id:ident : command => do
  let n := root ++ `RoleLoader ++ id.getId
  liftCoreM (recheck n)
  unless (← getEnv).contains (nameOfProof n) do
    throwError "Expected a stack block at {n}"

elab "elf_guard " id:ident : command => do
  let n := src ++ id.getId
  liftCoreM (recheck n)
  unless (← getEnv).contains (nameOfProof n) do
    throwError "Expected an ELF block at {n}"

end Recheck
end Kernel.Proofs.Direct.ProcRecovery.Cold
