import Lean
import Kernel.Proofs.UserFaultFileChecked
import Kernel.Proofs.AssemblyPhysicalLeaf

namespace Kernel.Proofs.Registry.PC.FaultLeaf
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Direct Direct.SlotModel Direct.SlotModel.TrapLanding
open Direct.LoaderBoundary (Avoids AvoidCert)
open Direct.NetRun.DenialVisit (Widen PassiveBytes)
open Direct.SlotModel.SysTransition (GuardBytes)
open Direct.SlotModel.NanoTime.Sys (clockBytes)
open Direct.NetRun (BudgetBytes)
open UserFault
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

def LandSite (pc : Addr) (op : Form) : Prop :=
  Debug.Logged.Site pc op ∧ pc ≠ FsRun.lm.rxCopyEntryPc

def Keep (p : Addr) : Prop := Widen SysTransition.History.Protected p

abbrev Landing := AvoidCert Keep (PC.Site LandSite)

def DispatchKeep (p : Addr) : Prop := Keep p ∨ Trap.Ist p

abbrev Proof := AvoidCert DispatchKeep PC.Avoid.OtherSite

theorem landMark {pc : Addr} {op : Form} (site : Debug.Logged.Site pc op)
    (other : (pc == 0x205b90) = false) : LandSite pc op := by
  refine ⟨site,?_⟩
  intro hit
  change pc = 0x205b90 at hit
  rw [hit] at other
  contradiction

theorem skipCopy {pc : Addr} {b : UInt8} {rest : List UInt8} (enc : Encoded pc (b :: rest))
    (hb : b ≠ 0x55) : (pc == 0x205b90) = false := by
  cases h : pc == 0x205b90
  · rfl
  · exfalso
    have eq : pc = 0x205b90 := beq_iff_eq.mp h
    subst eq
    have first := congrArg List.head? enc.2.2
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons] at first
    simp only [List.head?_cons,Option.some.injEq] at first
    exact hb (first.symm.trans (by decide +kernel))

theorem keepInput (p : Addr) (h : Keep p) : Inputs p :=
  Widen.input SysTransition.History.protectedInput p h

def Far (s len : Nat) : Prop :=
  (s + len ≤ 0x20d1f4 ∨ 0x20d208 ≤ s) ∧ (s + len ≤ 0x629968 ∨ 0x629978 ≤ s) ∧
    (s + len ≤ 0x62a988 ∨ 0x62a998 ≤ s) ∧ (s + len ≤ 0x62a9e0 ∨ 0x62a9e2 ≤ s)

instance (s len : Nat) : Decidable (Far s len) := by unfold Far; infer_instance

theorem widenFar {P : Addr → Prop} {a : Addr} {n : Nat} {v : BitVec n}
    (old : Avoids P (Write.store a v).journal) (sub : ∀ p, GuardBytes p → P p)
    (hi : a.toNat + n/8 ≤ 2^64) (far : Far a.toNat (n/8)) :
    Avoids (Widen P) (Write.store a v).journal := by
  have away : Avoids (fun p => Window 0x20d1f4 4 p ∨ clockBytes p ∨ BudgetBytes p ∨
      Window 0x62a9e0 2 p) (Write.store a v).journal := by
    refine .store old.1 ?_ hi
    intro p hp hit
    unfold Far at far
    unfold Window at hp
    rcases hit with pid | (c | d) | budget | admin
    · unfold Window at pid; omega
    · unfold Window at c; omega
    · unfold Window at d; omega
    · unfold BudgetBytes Window at budget; omega
    · unfold Window at admin; omega
  refine ⟨old.1,fun p b mem h => ?_⟩
  rcases h with orig | guard | pid | clock | budget | admin
  · exact old.2 p b mem orig
  · exact old.2 p b mem (sub p guard)
  · exact away.2 p b mem (.inl pid)
  · exact away.2 p b mem (.inr (.inl clock))
  · exact away.2 p b mem (.inr (.inr (.inl budget)))
  · exact away.2 p b mem (.inr (.inr (.inr admin)))

theorem guardProtected (p : Addr) (h : GuardBytes p) : SysTransition.History.Protected p :=
  .inl (.inl h)

theorem storeW {a : Addr} {n : Nat} {v : BitVec n}
    (mac : Separate a (n/8) 0x62a9c6 6) (flag : Separate a (n/8) 0x62a9d8 4)
    (lo : 0x222ae0 ≤ a.toNat) (hi : a.toNat + n/8 ≤ 0x1a00000)
    (far : decide (Far a.toNat (n/8)) = true) :
    Avoids Keep (Write.store a v).journal :=
  widenFar (FaultFiles.store mac flag lo hi) guardProtected (by omega) (of_decide_eq_true far)

theorem Land.SlotModel.TrapLanding.Debug.Logged.push {x : View} {ip : Addr}
    (site : Trap.Site ip (Trap.Form.push 0x50)) (pc : x.pc = ip) (sp : x.regs[4] = 0x121ffd8) :
    AvoidCert Inputs (PC.Site LandSite) 1 x (fun y => y = Debug.pushed x) := by
  have ok : (ip == 0x202310) = false := Registry.PC.Fault.skipCode site.bytes (by decide)
  have other : (ip == 0x205b90) = false := skipCopy site.bytes (by decide)
  refine AvoidCert.issue (PC.stamp _ _ _ (landMark (Debug.Logged.ist site (fun _ => rfl)) other) ok)
    ?_ ?_ (fun _ => ?_) (fun _ => ?_)
  case refine_1 => first | rfl | (direct_regs [sp,pc]; done)
  all_goals try direct_regs [Trap.Form.push,Trap.Form.pop,Trap.Form.load64,Trap.Form.test8,
     Trap.Form.cmpMem64Reg,Trap.Form.cmpMem8,Trap.Form.andMem64Imm32,shortReg,sp,pc]
  · ist_guard
  · exact Debug.Logged.write 0x121ffd0 _ (by decide) (by decide)
  apply AvoidCert.done
  simp [Debug.pushed,Debug.scratch,View.put,pc]

end Kernel.Proofs.Registry.PC.FaultLeaf

namespace Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform UserFault
open Direct.LoaderBoundary (AvoidCert Avoids)
open Debug.Logged (standard)
open Kernel.Proofs.Registry.PC.FaultLeaf (Keep Landing LandSite landMark skipCopy storeW)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {x : View} {v : Int}

theorem _root_.Kernel.Proofs.Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection.push {x : View} {ip : Addr} {imm : BitVec 8} {a : Addr}
    (ins : Encoded ip (Form.pushImm8 imm).bytes)
    (pc : x.pc = ip) (ptr : x.sp - 8 = a)
    (area : Inside Workspace a 8)
    (log : ∀ u : Addr, Avoids Keep (Write.store a u).journal) :
    Landing 1 x (fun y => y =
      ⟨x.pc+2,x.put 4 a,x.flags,memStore x.ram a (imm.signExtend 64)⟩) := by
  have ok : (ip == 0x202310) = false := Registry.PC.Fault.skipCode ins (by decide)
  have other : (ip == 0x205b90) = false := skipCopy ins (by decide)
  refine AvoidCert.issue (Registry.PC.stamp _ _ _ (landMark (standard (pushSite ins) (fun _ => rfl)) other) ok)
    pc ?_ ?_ fun _ => ?_
  · change Inside Workspace (x.sp - 8) 8
    rw [ptr]
    exact area
  · intro _
    change Avoids _ (Write.store (x.sp-8) (imm.signExtend 64)).journal
    rw [ptr]
    exact log _
  apply AvoidCert.done
  simp only [Form.pushImm8,Effect.apply,Write.ram,ptr]
  all_goals rfl

theorem _root_.Kernel.Proofs.Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection.number {x : View} {v : Int} {h : Hardware v}
    (c : Code v h) (pc : x.pc = pushPc v h) (sp : x.regs[4] = 0x123ffd0) :
    Landing 2 x (fun y => y = header x (vector v)) := by
  have jumpSite : SlotModel.Site (pushPc v h + 2) (Form.jmp32 (rel (pushPc v h))) :=
    ⟨Form.jmp32_ok _,Form.jmp32_local _,c.jump,by intro s t; rfl⟩
  have ok : (pushPc v h + 2 == 0x202310) = false := Registry.PC.Fault.skipCode c.jump (by decide)
  have other : (pushPc v h + 2 == 0x205b90) = false := skipCopy c.jump (by decide)
  have ptr : x.sp - 8 = 0x123ffc8 := by
    change x.regs[4] - 8 = _
    rw [sp]
    rfl
  apply (Kernel.Proofs.Registry.PC.FaultLeaf.Land.SlotModel.TrapLanding.Protection.push c.push pc ptr
    (by slot_guard []) (fun _ => storeW (by decide) (by decide) (by decide) (by decide) (by decide))).bind (k := 1)
  rintro _ rfl
  refine AvoidCert.jump (Registry.PC.stamp _ _ _ (landMark (standard jumpSite (fun _ => rfl)) other) ok)
    0x207470 c.dest (by decide) (congrArg (fun a : Addr => a + 2) pc) (.done ?_)
  rw [c.word]
  all_goals rfl

end Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection

namespace Kernel.Proofs.Registry.PC.FaultLeaf
open Lean Elab Command
set_option autoImplicit false

structure Rule where
  base : Name
  site : Name
  proof : Name
  proofNew : Name
  siteNew : Expr
  stamp : Expr → Expr → Expr → Expr
  leaves : List (Name × Nat) := []
  extra : List (Name × Name) := []
  apps : List (Name × Name × Nat) := []

private def owned (n : Name) : Bool :=
  (`Kernel.Proofs.Direct).isPrefixOf n || (`_private.Kernel.Proofs).isPrefixOf n

private def checkedOf (r : Rule) (n : Name) : Name :=
  if (`Kernel.Proofs.Direct).isPrefixOf n then n.replacePrefix `Kernel.Proofs.Direct r.base
  else r.base ++ `Local ++ n

private def target (r : Rule) (n : Name) : Bool :=
  n == r.site || n == r.proof || r.extra.any (·.1 == n) || r.apps.any (·.1 == n)

private partial def reaches (r : Rule) (env : Environment) (seen : List Name) (n : Name) : Bool :=
  if target r n then true
  else if seen.contains n || !owned n then false
  else match env.find? n with
    | some (.defnInfo d) =>
      (d.type.getUsedConstants ++ d.value.getUsedConstants).any (reaches r env (n :: seen))
    | _ => false

private def renamed (r : Rule) (env : Environment) (n : Name) (us : List Level) : Option Expr := do
  guard (owned n)
  if let .str _ key := n then
    guard (!key.startsWith "_proof_")
  if env.contains (checkedOf r n) then return mkConst (checkedOf r n) us
  if n == r.site then return r.siteNew
  if n == r.proof then return mkConst r.proofNew us
  if r.leaves.any (·.1 == n) then return mkConst n us
  if let some (_,m) := r.extra.find? (·.1 == n) then return mkConst m us
  if let some (_,g,_) := r.apps.find? (·.1 == n) then return mkConst g us
  none

private def leafApp (r : Rule) (x : Expr) : Option Expr := do
  let .const f _ := x.getAppFn | none
  let (_,arity) ← r.leaves.find? (·.1 == f)
  guard (x.getAppNumArgs == arity)
  let args := x.getAppArgs
  return r.stamp args[0]! args[1]! x

private def trueRefl : Expr :=
  mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.true)

private def storeApp (r : Rule) (x : Expr) : Option (Name × Array Expr) := do
  let .const f _ := x.getAppFn | none
  let (_,g,arity) ← r.apps.find? (·.1 == f)
  guard (x.getAppNumArgs == arity)
  return (g,x.getAppArgs)

private partial def translate (r : Rule) (env : Environment) (e : Expr) : Expr :=
  e.replace fun x => match leafApp r x with
    | some y => some y
    | none => match storeApp r x with
      | some (g,args) => some (mkApp (mkAppN (mkConst g) (args.map (translate r env))) trueRefl)
      | none => match x with
        | .const n us => renamed r env n us
        | _ => none

private def stampProof (r : Rule) (name : Name) (type : Expr) : Option Expr := do
  let .app (.app (.const s _) pc) op := type | none
  guard (s == r.site)
  return r.stamp pc op (mkConst name)

private partial def certify (r : Rule) (name : Name) : CoreM Unit := do
  let env ← getEnv
  if !owned name || (renamed r env name []).isSome then return
  match env.find? name with
  | some (.defnInfo d) =>
    if !reaches r env [] name || target r name then return
    for dep in d.type.getUsedConstants ++ d.value.getUsedConstants do
      certify r dep
    let env ← getEnv
    let dv : DefinitionVal := { d with
      name := checkedOf r name
      type := translate r env d.type
      value := translate r env d.value
      all := [checkedOf r name] }
    try
      addDecl (.defnDecl dv)
    catch ex =>
      throwError "Stamping {name} failed\n{ex.toMessageData}"
  | some (.thmInfo d) =>
    if !d.type.getUsedConstants.any (reaches r env []) then return
    let leaf := stampProof r name d.type
    for dep in d.type.getUsedConstants do
      certify r dep
    if leaf.isNone then
      for dep in d.value.getUsedConstants do
        if let some (.thmInfo a) := env.find? dep then
          if a.type.getUsedConstants.any (reaches r env []) then certify r dep
        else certify r dep
    let env ← getEnv
    let type := translate r env d.type
    let value := match leaf with
      | some proof => proof
      | none => translate r env d.value
    try
      addDecl (.thmDecl { name := checkedOf r name, type, value, levelParams := d.levelParams })
    catch ex =>
      throwError "Stamping {name} failed\n{ex.toMessageData}"
  | _ => return

private def falseTest : Expr :=
  mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst `Bool.false)

def landingLeafRule : Rule where
  base := `Kernel.Proofs.Registry.PC.FaultLeaf.Land
  site := `Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.Site
  proof := `Kernel.Proofs.Direct.SlotModel.TrapLanding.Protection.Block
  proofNew := `Kernel.Proofs.Registry.PC.FaultLeaf.Landing
  siteNew := mkApp (mkConst `Kernel.Proofs.Registry.PC.Site) (mkConst `Kernel.Proofs.Registry.PC.FaultLeaf.LandSite)
  stamp pc op site := mkApp5 (mkConst `Kernel.Proofs.Registry.PC.stamp)
    (mkConst `Kernel.Proofs.Registry.PC.FaultLeaf.LandSite) pc op
    (mkApp4 (mkConst `Kernel.Proofs.Registry.PC.FaultLeaf.landMark) pc op site falseTest) falseTest
  leaves := [(`Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.standard,4),
    (`Kernel.Proofs.Direct.SlotModel.TrapLanding.Debug.Logged.ist,4)]
  extra := [(`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.Protected,`Kernel.Proofs.Registry.PC.FaultLeaf.Keep),
    (`Kernel.Proofs.Direct.SlotModel.SysTransition.protectedInput,`Kernel.Proofs.Registry.PC.FaultLeaf.keepInput),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedSavedRsp,`Kernel.Proofs.Registry.PC.FaultLeaf.savedRspW),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedFrameWord,`Kernel.Proofs.Registry.PC.FaultLeaf.frameWordW)]
  apps := [(`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedStore,`Kernel.Proofs.Registry.PC.FaultLeaf.storeW,7),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedConst,`Kernel.Proofs.Registry.PC.FaultLeaf.constW,6)]

def faultLeafRule : Rule where
  base := `Kernel.Proofs.Registry.PC.FaultLeaf.Dispatch
  site := `Kernel.Proofs.Direct.SlotModel.Site
  proof := `Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal.Block
  proofNew := `Kernel.Proofs.Registry.PC.FaultLeaf.Proof
  siteNew := mkConst `Kernel.Proofs.Registry.PC.Avoid.OtherSite
  stamp pc op site := mkApp6 (mkConst `Kernel.Proofs.Registry.PC.Avoid.markOther) pc op site falseTest
    (mkConst `Kernel.Proofs.Registry.PC.Mx.unchanged) falseTest
  extra := [(`Kernel.Proofs.Direct.SlotModel.FaultDispatch.Journal.Keep,`Kernel.Proofs.Registry.PC.FaultLeaf.DispatchKeep),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.Protected,`Kernel.Proofs.Registry.PC.FaultLeaf.Keep),
    (`Kernel.Proofs.Direct.SlotModel.SysTransition.protectedInput,`Kernel.Proofs.Registry.PC.FaultLeaf.keepInput),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedSavedRsp,`Kernel.Proofs.Registry.PC.FaultLeaf.savedRspW),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedFrameWord,`Kernel.Proofs.Registry.PC.FaultLeaf.frameWordW)]
  apps := [(`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedStore,`Kernel.Proofs.Registry.PC.FaultLeaf.storeW,7),
    (`Kernel.Proofs.Direct.SlotModel.LoaderBoundary.protectedConst,`Kernel.Proofs.Registry.PC.FaultLeaf.constW,6)]

elab "fault_leaf " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify faultLeafRule name)
  unless (← getEnv).contains (checkedOf faultLeafRule name) do
    throwError "Expected a fault_dispatch certificate at {name}"

elab "landing_leaf " id:ident : command => do
  let name := `Kernel.Proofs.Direct ++ id.getId
  liftCoreM (certify landingLeafRule name)
  unless (← getEnv).contains (checkedOf landingLeafRule name) do
    throwError "Expected a trap landing certificate at {name}"

end Kernel.Proofs.Registry.PC.FaultLeaf
