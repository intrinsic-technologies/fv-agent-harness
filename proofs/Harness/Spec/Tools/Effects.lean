import Kernel.Spec.Machine.Model
import Kernel.Spec.Machine.Virtual
import Harness.Spec.Images.Tools
import Harness.Spec.Channel.Harness.Workspace.Dispatch

set_option autoImplicit false

namespace Harness.Spec.ToolsEffects

open X86 X86.Machine X86.Helpers
open Kernel.Spec.Machine
open JobChannel (Bytes)
open JobChannel.Harness (Tool literal)
open JobChannel.Harness.Tools (Action Path UnderWork)
open JobChannel.Harness.Workspace (Attempt Choices Request)

abbrev Word := BitVec 64
abbrev Reg := BitVec 5

def bump (a : Word) (n : Nat) : Word := a + BitVec.ofNat 64 n

structure StatusFlags where
  CF : Bool
  PF : Bool
  AF : Bool
  ZF : Bool
  SF : Bool
  OF : Bool
  deriving DecidableEq, Repr

/-- SysV callee-saved registers (`RBX`, `RBP`, `R12`–`R15`). -/
def preserved : List Reg := [3, 5, 12, 13, 14, 15]

def Kept {σ : Type} (s t : X86.State σ) : Prop :=
  ∀ r ∈ preserved, gpr t r = gpr s r

def Resident {σ : Type} [PhysicalMemory σ] (m : σ) (a : Word) (b : Bytes) : Prop :=
  ∀ i (h : i < b.length), PhysicalMemory.read m (bump a i) = some b[i]

structure Entry where
  addr : Nat
  path : Path
  mode : Nat
  data : Nat
  size : Nat

def manifest : List Entry :=
  [⟨0x317f, ⟨[literal "bin", literal "tinycc"]⟩, 493, 0x47000, 0x68320⟩,
   ⟨0x30e2, ⟨[literal "README.md"]⟩, 420, 0x3440, 0x17b⟩,
   ⟨0x30bb, ⟨[literal "examples.c"]⟩, 420, 0x35c0, 0x19b⟩,
   ⟨0x31c2, ⟨[literal "notes.md"]⟩, 420, 0x3760, 0x310⟩]

def Entry.file (e : Entry) : JobChannel.Harness.Workspace.File :=
  ⟨e.path, e.mode,
    (List.range e.size).map fun i => JobChannel.HTTPS.Agent.ToolsElf.atOffset ((if e.data = 0x47000 then 0xe000 else 0x1000 + e.data) + i)⟩

structure Resources where
  fd : Word
  pid : Word
  rd : BitVec 32
  wr : BitVec 32

def Resources.Fresh (q : Resources) : Prop :=
  2 ≤ q.fd.toNat ∧ 2 ≤ q.rd.toNat ∧ 2 ≤ q.wr.toNat ∧
  q.rd ≠ q.wr ∧ q.rd.signExtend 64 = q.rd.setWidth 64 ∧
    q.wr.signExtend 64 = q.wr.setWidth 64

def following (i : Nat) : List Nat :=
  if i < 0x1cc9 then
    if i < 0x1a42 then
      if i < 0x185c then
        if i < 0x10a4 then
          if i < 0x1072 then
            []
          else if i < 0x1074 then
              [0x1072,0x10a4]
            else []
        else if i < 0x182a then
            if i < 0x10a6 then
              [0x1072,0x10a4]
            else []
          else if i < 0x182f then
              [0x182a,0x185c,0x225d]
            else []
      else if i < 0x1944 then
          if i < 0x1929 then
            if i < 0x1861 then
              [0x182a,0x185c,0x21f0]
            else []
          else if i < 0x192b then
              [0x1944]
            else []
        else if i < 0x19e1 then
            if i < 0x1949 then
              [0x1072,0x1954]
            else []
          else if i < 0x19e6 then
              [0x225d]
            else []
    else if i < 0x1c48 then
        if i < 0x1a8c then
          if i < 0x1a44 then
            [0x1a8a]
          else if i < 0x1a8a then
              []
            else [0x1a8a,0x1b17]
        else if i < 0x1b61 then
            if i < 0x1b5c then
              []
            else [0x225d]
          else if i < 0x1c43 then
              []
            else [0x1c56,0x225d]
      else if i < 0x1c6f then
          if i < 0x1c58 then
            if i < 0x1c56 then
              []
            else [0x1c6d,0x20a3]
          else if i < 0x1c6d then
              []
            else [0x1cc7,0x1ff2]
        else if i < 0x1cb3 then
            if i < 0x1cb1 then
              []
            else [0x1cc7]
          else if i < 0x1cc7 then
              []
            else [0x1cb1,0x1cc7,0x1d0e]
  else if i < 0x20cb then
      if i < 0x1e07 then
        if i < 0x1d2d then
          if i < 0x1d0e then
            []
          else if i < 0x1d10 then
              [0x1d2d]
            else []
        else if i < 0x1d9a then
            if i < 0x1d2f then
              [0x1d2d]
            else []
          else if i < 0x1d9c then
              [0x1e07]
            else []
      else if i < 0x20a3 then
          if i < 0x1f92 then
            if i < 0x1e09 then
              [0x1dc8,0x1e07,0x1ee8]
            else []
          else if i < 0x1f97 then
              [0x225d]
            else []
        else if i < 0x20b3 then
            if i < 0x20a5 then
              [0x20b3]
            else []
          else if i < 0x20b8 then
              [0x20cb,0x20df,0x225d]
            else []
    else if i < 0x21f0 then
        if i < 0x2141 then
          if i < 0x20f0 then
            if i < 0x20d0 then
              [0x20df,0x20f0,0x2141,0x225d]
            else []
          else if i < 0x20f2 then
              [0x2141]
            else []
        else if i < 0x21b2 then
            if i < 0x2143 then
              [0x21b2]
            else []
          else if i < 0x21b7 then
              [0x1072,0x21c1]
            else []
      else if i < 0x2219 then
          if i < 0x2209 then
            if i < 0x21f2 then
              [0x2209]
            else []
          else if i < 0x220e then
              [0x1072,0x2219]
            else []
        else if i < 0x2230 then
            if i < 0x221b then
              [0x2230]
            else []
          else if i < 0x2235 then
              [0x225d]
            else []

inductive Continuation : Nat → Nat → Prop where
  | from1785 : Continuation 0x1785 0x178a
  | from17bf : Continuation 0x17bf 0x17c4
  | from17e8 : Continuation 0x17e8 0x17ed
  | from182a : Continuation 0x182a 0x182f
  | from185c : Continuation 0x185c 0x1861
  | from18d4 : Continuation 0x18d4 0x18d9
  | from190b : Continuation 0x190b 0x1910
  | from1944 : Continuation 0x1944 0x1949
  | from1970 : Continuation 0x1970 0x1975
  | from197b : Continuation 0x197b 0x1980
  | from198a : Continuation 0x198a 0x198f
  | from19a9 : Continuation 0x19a9 0x19ae
  | from19e1 : Continuation 0x19e1 0x19e6
  | from1a00 : Continuation 0x1a00 0x1a05
  | from1a0f : Continuation 0x1a0f 0x1a14
  | from1a1e : Continuation 0x1a1e 0x1a23
  | from1aa8 : Continuation 0x1aa8 0x1aad
  | from1ac6 : Continuation 0x1ac6 0x1acb
  | from1adb : Continuation 0x1adb 0x1ae0
  | from1afa : Continuation 0x1afa 0x1aff
  | from1b42 : Continuation 0x1b42 0x1b47
  | from1b5c : Continuation 0x1b5c 0x1b61
  | from1b93 : Continuation 0x1b93 0x1b98
  | from1ba2 : Continuation 0x1ba2 0x1ba7
  | from1bb8 : Continuation 0x1bb8 0x1bbd
  | from1bce : Continuation 0x1bce 0x1bd3
  | from1be1 : Continuation 0x1be1 0x1be6
  | from1bf0 : Continuation 0x1bf0 0x1bf5
  | from1bfb : Continuation 0x1bfb 0x1c00
  | from1c0a : Continuation 0x1c0a 0x1c0f
  | from1c16 : Continuation 0x1c16 0x1c1b
  | from1c25 : Continuation 0x1c25 0x1c2a
  | from1c43 : Continuation 0x1c43 0x1c48
  | from1cf5 : Continuation 0x1cf5 0x1cfa
  | from1d4f : Continuation 0x1d4f 0x1d54
  | from1d5a : Continuation 0x1d5a 0x1d5f
  | from1d77 : Continuation 0x1d77 0x1d7c
  | from1dd4 : Continuation 0x1dd4 0x1dd9
  | from1de3 : Continuation 0x1de3 0x1de8
  | from1e46 : Continuation 0x1e46 0x1e4b
  | from1e55 : Continuation 0x1e55 0x1e5a
  | from1e6c : Continuation 0x1e6c 0x1e71
  | from1e86 : Continuation 0x1e86 0x1e8b
  | from1ecc : Continuation 0x1ecc 0x1ed1
  | from1f07 : Continuation 0x1f07 0x1f0c
  | from1f27 : Continuation 0x1f27 0x1f2c
  | from1f92 : Continuation 0x1f92 0x1f97
  | from1fb1 : Continuation 0x1fb1 0x1fb6
  | from1fc0 : Continuation 0x1fc0 0x1fc5
  | from1fcf : Continuation 0x1fcf 0x1fd4
  | from202a : Continuation 0x202a 0x202f
  | from203f : Continuation 0x203f 0x2044
  | from204e : Continuation 0x204e 0x2053
  | from2060 : Continuation 0x2060 0x2065
  | from207d : Continuation 0x207d 0x2082
  | from20b3 : Continuation 0x20b3 0x20b8
  | from20cb : Continuation 0x20cb 0x20d0
  | from2182 : Continuation 0x2182 0x2187
  | from218d : Continuation 0x218d 0x2192
  | from219a : Continuation 0x219a 0x219f
  | from21b2 : Continuation 0x21b2 0x21b7
  | from2209 : Continuation 0x2209 0x220e
  | from2230 : Continuation 0x2230 0x2235
  | from1072 : Continuation 0x1072 0x1074
  | from10a4 : Continuation 0x10a4 0x10a6
  | from1929 : Continuation 0x1929 0x192b
  | from1954 : Continuation 0x1954 0x1956
  | from1a42 : Continuation 0x1a42 0x1a44
  | from1a8a : Continuation 0x1a8a 0x1a8c
  | from1b17 : Continuation 0x1b17 0x1b19
  | from1c56 : Continuation 0x1c56 0x1c58
  | from1c6d : Continuation 0x1c6d 0x1c6f
  | from1cb1 : Continuation 0x1cb1 0x1cb3
  | from1cc7 : Continuation 0x1cc7 0x1cc9
  | from1d0e : Continuation 0x1d0e 0x1d10
  | from1d2d : Continuation 0x1d2d 0x1d2f
  | from1d9a : Continuation 0x1d9a 0x1d9c
  | from1dc8 : Continuation 0x1dc8 0x1dca
  | from1e07 : Continuation 0x1e07 0x1e09
  | from1ee8 : Continuation 0x1ee8 0x1eea
  | from1ff2 : Continuation 0x1ff2 0x1ff4
  | from20a3 : Continuation 0x20a3 0x20a5
  | from20f0 : Continuation 0x20f0 0x20f2
  | from2141 : Continuation 0x2141 0x2143
  | from21f0 : Continuation 0x21f0 0x21f2
  | from2219 : Continuation 0x2219 0x221b
  | from225d : Continuation 0x225d 0x225f

def Saved {σ : Type} (i : Nat) (s t : X86.State σ) : Prop :=
  Kept s t ∧ (i = 0x21f0 → gpr t 7 = gpr s 7)

def calls : List Word := [0, 1, 4, 5, 8, 10, 11, 12, 15, 22, 23, 24, 25, 27, 28, 30]

def trapSites : List Nat :=
  [0x1072, 0x10a4, 0x1929, 0x1954, 0x1a42, 0x1a8a, 0x1b17, 0x1c56, 0x1c6d, 0x1cb1, 0x1cc7,
   0x1d0e, 0x1d2d, 0x1d9a, 0x1dc8, 0x1e07, 0x1ee8, 0x1ff2, 0x20a3, 0x20df, 0x20f0, 0x2141,
   0x21c1, 0x21f0, 0x2219, 0x225d]

inductive Schedule (initial : List Nat) : List Nat → List Nat → Prop where
  | start : Schedule initial [] initial
  | emit {xs allowed i} : Schedule initial xs allowed → i ∈ allowed →
      Schedule initial (i :: xs) (following i)

end Harness.Spec.ToolsEffects
