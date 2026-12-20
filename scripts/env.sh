#!/usr/bin/env bash
# Source from project scripts. Respect an existing elan installation.
export PATH="${ELAN_HOME:-${HOME}/.elan}/bin:${PATH}"
